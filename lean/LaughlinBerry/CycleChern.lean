-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.PinConn
public import LaughlinBerry.PointDegree
public import LaughlinBerry.Reciprocity
public import LaughlinBerry.Protect

@[expose] public section

/-!
# The Chern character on product cycles

The Chern character of the bundle of ground states over the fluxes and the pins, tested on all product
cycles.

Plan of the proof, in the namespace `CycleChern`.

* `shift_eq`: a shift of the fluxes by a constant `u` does not change the integral.
* The integral is the one of the model connection (`exists_pinConn`): its Chern character is the one of the
  bundle `V` at the flux of the reduced line, plus a scalar form.
* `chernChar_expand`, `mean_basic`, `mean_twisted`: the mean over `u` in the unit cube. The curvature plus a
  scalar is expanded over the subsets of the factors, and the mean for the coordinate tori extends to all
  vectors, because the Chern character is alternating.
* `quot_cont`, `mean_swap`: the integrand, divided by the area densities, is continuous, so the mean can be
  taken under the integral.
* `Cl`, `Cl2`, `Ex`: closed one-forms, closed two-forms and exact two-forms on the parameters.
  `exists_exact`: the model form and the state form differ by an exact form, and `stokes_forms` applies.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex LaughlinSurface

noncomputable section

set_option linter.unusedSectionVars false

namespace LaughlinBerry

namespace CycleChern

/-! ### Products, signs and traces -/

section Algebra

variable {B : Type*} [Ring B]

theorem ofFn_prod_succ {m : ℕ} (X : Fin (m + 1) → B) :
    (List.ofFn X).prod = X 0 * (List.ofFn fun i => X (Fin.succ i)).prod := by
  rw [List.ofFn_succ, List.prod_cons]

theorem ofFn_update_add {m : ℕ} (X : Fin m → B) (k : Fin m) (x y : B) :
    (List.ofFn (Function.update X k (x + y))).prod =
      (List.ofFn (Function.update X k x)).prod + (List.ofFn (Function.update X k y)).prod := by
  have := (MultilinearMap.mkPiAlgebraFin ℤ m B).map_update_add X k x y
  simpa only [MultilinearMap.mkPiAlgebraFin_apply] using this

/-- The sign of a permutation as a complex number. -/
def sg {J : Type*} [Fintype J] [DecidableEq J] (σ : Equiv.Perm J) : ℂ :=
  ((Equiv.Perm.sign σ : ℤ) : ℂ)

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem sg_mul (σ ρ : Equiv.Perm J) : sg (σ * ρ) = sg σ * sg ρ := by
  simp [sg, Equiv.Perm.sign_mul]

end Algebra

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

end Trace

section Mul

variable {B : Type*} [NormedRing B] [NormedSpace ℝ B]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

variable (B) in
/-- The multiplication is a bounded real bilinear map. -/
abbrev Bil : Prop := IsBoundedBilinearMap ℝ fun x : B × B => x.1 * x.2

variable (hB : Bil B)
include hB

theorem smooth_mul {f g : W → B} {p : W} {n : WithTop ℕ∞} (hf : ContDiffAt ℝ n f p) (hg : ContDiffAt ℝ n g p) :
    ContDiffAt ℝ n (fun q => f q * g q) p :=
  hB.contDiff.contDiffAt.comp p (hf.prodMk hg)

theorem smooth_prod {m : ℕ} {X : Fin m → W → B} {p : W} {n : WithTop ℕ∞} (hX : ∀ i, ContDiffAt ℝ n (X i) p) :
    ContDiffAt ℝ n (fun q => (List.ofFn fun i => X i q).prod) p := by
  induction m with
  | zero => simpa using contDiffAt_const
  | succ m ih =>
    simp only [ofFn_prod_succ]
    exact smooth_mul hB (hX 0) (ih fun i => hX i.succ)


end Mul

section Charts

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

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


end Charts

section Mult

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


end Mult

end CycleChern

namespace CycleChern

/-! ### A curvature plus a scalar -/

section Expand

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

open Classical in
/-- A permutation of `J` acts on `I ⊇ J`. -/
def pext (f : J → I) (hf : Function.Injective f) (τ : Equiv.Perm J) : Equiv.Perm I :=
  τ.extendDomain (Equiv.ofInjective f hf)

theorem pext_apply (f : J → I) (hf : Function.Injective f) (τ : Equiv.Perm J) (x : J) :
    pext f hf τ (f x) = f (τ x) := by
  classical
  exact Equiv.Perm.extendDomain_apply_image τ (Equiv.ofInjective f hf) x

theorem pext_off (f : J → I) (hf : Function.Injective f) (τ : Equiv.Perm J) {y : I} (h : y ∉ Set.range f) :
    pext f hf τ y = y := by
  classical
  exact Equiv.Perm.extendDomain_apply_not_subtype τ (Equiv.ofInjective f hf) h

theorem sg_pext (f : J → I) (hf : Function.Injective f) (τ : Equiv.Perm J) : sg (pext f hf τ) = sg τ := by
  classical
  rw [sg, sg, pext, Equiv.Perm.sign_extendDomain]

/-- A sum over permutations, sorted by the cosets of the permutations of `J`. -/
theorem coset (f : J → I) (hf : Function.Injective f) (g : Equiv.Perm I → ℂ) :
    ∑ σ, g σ = (1 / (Fintype.card (Equiv.Perm J) : ℂ)) * ∑ σ, ∑ τ, g (σ * pext f hf τ) := by
  rw [Finset.sum_comm]
  have h1 : ∀ τ, ∑ σ, g (σ * pext f hf τ) = ∑ σ, g σ := fun τ =>
    Equiv.sum_comp (Equiv.mulRight (pext f hf τ)) g
  have h2 : (Fintype.card (Equiv.Perm J) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

variable {m : ℕ}

/-- The elements of `S` in their order. -/
def en (S : Finset (Fin m)) : List (Fin m) := (List.finRange m).filter (· ∈ S)

/-- The pairs of indices over `S`. -/
def emb (S : Finset (Fin m)) (q : Fin (en S).length × Fin 2) : Fin m × Fin 2 := ((en S).get q.1, q.2)

theorem emb_injective (S : Finset (Fin m)) : Function.Injective (emb S) := by
  rintro ⟨i, d⟩ ⟨i', d'⟩ h
  have h1 : (en S).Nodup := (List.nodup_finRange m).filter _
  have h2 := List.nodup_iff_injective_get.1 h1 (congrArg Prod.fst h)
  have h3 : d = d' := congrArg (fun q : Fin m × Fin 2 => q.2) h
  exact Prod.ext h2 h3

theorem emb_mem (S : Finset (Fin m)) (q : Fin (en S).length × Fin 2) : (emb S q).1 ∈ S := by
  have h1 : (en S).get q.1 ∈ en S := List.get_mem _ _
  have h2 := (List.mem_filter.1 h1).2
  change (en S).get q.1 ∈ S
  simpa using h2

theorem emb_off {S : Finset (Fin m)} {i : Fin m} (h : i ∈ Sᶜ) (d : Fin 2) : (i, d) ∉ Set.range (emb S) := by
  rintro ⟨q, hq⟩
  have h1 := emb_mem S q
  rw [hq] at h1
  exact (Finset.mem_compl.1 h) h1

section Ring

variable {B : Type*} [Ring B]

theorem prod_drop {P : B} (hP : P * P = P) {Y : Fin m → B} (hr : ∀ i, Y i * P = Y i)
    (S : Finset (Fin m)) (l : List (Fin m)) :
    P * (l.map (S.piecewise Y fun _ => P)).prod = P * ((l.filter (· ∈ S)).map Y).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    by_cases h : i ∈ S
    · rw [List.map_cons, List.prod_cons, List.filter_cons_of_pos (by simpa using h), List.map_cons,
        List.prod_cons, Finset.piecewise_eq_of_mem _ _ _ h, ← hr i, mul_assoc (Y i) P, ih, mul_assoc (Y i) P]
    · rw [List.map_cons, List.prod_cons, List.filter_cons_of_neg (by simpa using h),
        Finset.piecewise_eq_of_notMem _ _ _ h, ← mul_assoc, hP, ih]

theorem prod_drop' {P : B} (hP : P * P = P) {Y : Fin m → B} (hr : ∀ i, Y i * P = Y i)
    (S : Finset (Fin m)) :
    P * (List.ofFn (S.piecewise Y fun _ => P)).prod = P * (List.ofFn fun i => Y ((en S).get i)).prod := by
  have h1 : (List.ofFn (S.piecewise Y fun _ => P)) = (List.finRange m).map (S.piecewise Y fun _ => P) :=
    List.ofFn_eq_map
  have h2 : (List.ofFn fun i => Y ((en S).get i)) = (en S).map Y := by
    conv_rhs => rw [← List.ofFn_get (en S)]
    rw [List.map_ofFn]
    rfl
  rw [h1, h2, prod_drop hP hr S, en]

variable [Algebra ℂ B]

theorem prod_expand (Y : Fin m → B) (P : B) (μ : Fin m → ℂ) : (List.ofFn fun i => Y i + μ i • P).prod =
    ∑ S : Finset (Fin m), (∏ i ∈ Sᶜ, μ i) • (List.ofFn (S.piecewise Y fun _ => P)).prod := by
  have h := (MultilinearMap.mkPiAlgebraFin ℂ m B).map_add_univ Y (fun i => μ i • P)
  rw [MultilinearMap.mkPiAlgebraFin_apply] at h
  refine Eq.trans ?_ (h.trans (Finset.sum_congr rfl fun S _ => ?_))
  · rfl
  · have h1 : (S.piecewise Y fun i => μ i • P) =
        Sᶜ.piecewise (fun i => μ i • (S.piecewise Y fun _ => P) i) (S.piecewise Y fun _ => P) := by
      funext i
      by_cases hi : i ∈ S
      · simp [hi]
      · simp [hi]
    rw [h1, MultilinearMap.map_piecewise_smul, MultilinearMap.mkPiAlgebraFin_apply]

end Ring

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem trOn_proj {Φ : F →L[ℂ] F} (hΦ : IsStarProjection Φ) (X : F →L[ℂ] F) :
    trOn (rg Φ) (Φ * X) = trOn (rg Φ) X := by
  rw [trOn, trOn]
  congr 1
  ext x
  change ((rg Φ).orthogonalProjectionOnto (Φ (X x)) : F) = ((rg Φ).orthogonalProjectionOnto (X x) : F)
  rw [← Submodule.starProjection_apply, ← Submodule.starProjection_apply, starProjection_rg hΦ,
    starProjection_rg hΦ]
  exact congrArg (fun T : F →L[ℂ] F => T (X x)) hΦ.isIdempotentElem.eq

/-- The coefficients of the expansion. -/
def co (μ : Fin m × Fin 2 → Fin m × Fin 2 → ℂ) (S : Finset (Fin m)) (σ : Equiv.Perm (Fin m × Fin 2)) : ℂ :=
  (1 / (2 ^ m * m.factorial : ℂ)) * ((1 / (Fintype.card (Equiv.Perm (Fin (en S).length × Fin 2)) : ℂ)) *
    ((2 ^ (en S).length * (en S).length.factorial : ℂ) * (sg σ * ∏ i ∈ Sᶜ, μ (σ (i, 0)) (σ (i, 1)))))

/-- The Chern character of a curvature plus a scalar. -/
theorem chernChar_expand {Φ : F →L[ℂ] F} (hΦ : IsStarProjection Φ)
    {X : Fin m × Fin 2 → Fin m × Fin 2 → F →L[ℂ] F}
    (hr : ∀ q q', X q q' * Φ = X q q') (μ : Fin m × Fin 2 → Fin m × Fin 2 → ℂ) :
    chernChar (rg Φ) m (fun q q' => X q q' + μ q q' • Φ) = ∑ S : Finset (Fin m), ∑ σ,
      co μ S σ * chernChar (rg Φ) (en S).length fun q q' => X (σ (emb S q)) (σ (emb S q')) := by
  have hP : Φ * Φ = Φ := hΦ.isIdempotentElem.eq
  have h1 : ∀ σ : Equiv.Perm (Fin m × Fin 2),
      trOn (rg Φ) (List.ofFn fun i : Fin m => X (σ (i, 0)) (σ (i, 1)) + μ (σ (i, 0)) (σ (i, 1)) • Φ).prod =
        ∑ S : Finset (Fin m), (∏ i ∈ Sᶜ, μ (σ (i, 0)) (σ (i, 1))) *
          trOn (rg Φ) (List.ofFn fun i => X (σ (emb S (i, 0))) (σ (emb S (i, 1)))).prod := by
    intro σ
    rw [prod_expand (fun i => X (σ (i, 0)) (σ (i, 1))) Φ fun i => μ (σ (i, 0)) (σ (i, 1)), ← trL_apply, map_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [map_smul, smul_eq_mul, trL_apply, ← trOn_proj hΦ, prod_drop' hP (fun i => hr _ _) S,
      trOn_proj hΦ]
    rfl
  have h2 : ∀ S : Finset (Fin m), ∑ σ, sg σ * ((∏ i ∈ Sᶜ, μ (σ (i, 0)) (σ (i, 1))) *
      trOn (rg Φ) (List.ofFn fun i => X (σ (emb S (i, 0))) (σ (emb S (i, 1)))).prod) =
      (1 / (Fintype.card (Equiv.Perm (Fin (en S).length × Fin 2)) : ℂ)) * ∑ σ, ∑ τ,
        (sg σ * ∏ i ∈ Sᶜ, μ (σ (i, 0)) (σ (i, 1))) * (sg τ *
          trOn (rg Φ) (List.ofFn fun i => X (σ (emb S (τ (i, 0)))) (σ (emb S (τ (i, 1))))).prod) := by
    intro S
    rw [coset (emb S) (emb_injective S)]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    have h3 : ∀ i ∈ Sᶜ, μ ((σ * pext (emb S) (emb_injective S) τ) (i, 0))
        ((σ * pext (emb S) (emb_injective S) τ) (i, 1)) = μ (σ (i, 0)) (σ (i, 1)) := fun i hi => by
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, pext_off _ _ _ (emb_off hi 0), pext_off _ _ _ (emb_off hi 1)]
    have h4 : ∀ q, (σ * pext (emb S) (emb_injective S) τ) (emb S q) = σ (emb S (τ q)) := fun q => by
      rw [Equiv.Perm.mul_apply, pext_apply]
    rw [Finset.prod_congr rfl h3, sg_mul, sg_pext]
    simp only [h4]
    ring
  have h5 : chernChar (rg Φ) m (fun q q' => X q q' + μ q q' • Φ) =
      (1 / (2 ^ m * m.factorial : ℂ)) * ∑ S : Finset (Fin m), ∑ σ, sg σ * ((∏ i ∈ Sᶜ, μ (σ (i, 0)) (σ (i, 1))) *
        trOn (rg Φ) (List.ofFn fun i => X (σ (emb S (i, 0))) (σ (emb S (i, 1)))).prod) := by
    rw [chernChar, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [h1, Finset.mul_sum]
    rfl
  rw [h5, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [h2, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h6 : (2 ^ (en S).length * (en S).length.factorial : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ two_ne_zero) (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
  rw [co, chernChar, ← Finset.mul_sum]
  change _ = _ * (_ * ∑ τ, sg τ * _)
  have h7 := mul_one_div_cancel h6
  generalize (∑ τ, sg τ * trOn (rg Φ) (List.ofFn fun i => X (σ (emb S (τ (i, 0)))) (σ (emb S (τ (i, 1))))).prod) = T
  linear_combination (-((1 / (2 ^ m * m.factorial : ℂ)) *
    (1 / (Fintype.card (Equiv.Perm (Fin (en S).length × Fin 2)) : ℂ)) *
    (sg σ * ∏ i ∈ Sᶜ, μ (σ (i, 0)) (σ (i, 1))) * T)) * h7

/-- The scalar form as a Chern character in one dimension. -/
theorem expForm_eq (Θ : Fin m × Fin 2 → Fin m × Fin 2 → ℝ) : ((expForm m Θ : ℝ) : ℂ) =
    chernChar (rg (1 : ℂ →L[ℂ] ℂ)) m fun q q' => ((Θ q q' : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ) := by
  have h1 : ∀ c : ℂ, trOn (rg (1 : ℂ →L[ℂ] ℂ)) (c • (1 : ℂ →L[ℂ] ℂ)) = c := by
    intro c
    have h2 : IsStarProjection (1 : ℂ →L[ℂ] ℂ) := IsStarProjection.one _
    rw [trOn_frame h2 (K := ℂ) (S := ContinuousLinearMap.id ℂ ℂ) (S' := ContinuousLinearMap.id ℂ ℂ) (by rfl) (by rfl)]
    have h3 : (((ContinuousLinearMap.id ℂ ℂ) ∘L (c • (1 : ℂ →L[ℂ] ℂ)) ∘L (ContinuousLinearMap.id ℂ ℂ) :
        ℂ →L[ℂ] ℂ) : ℂ →ₗ[ℂ] ℂ) = c • LinearMap.id := by
      ext
      simp
    rw [h3, map_smul, LinearMap.trace_id]
    simp
  have h4 : ∀ (n : ℕ) (c : Fin n → ℂ), (List.ofFn fun i => c i • (1 : ℂ →L[ℂ] ℂ)).prod = (∏ i, c i) • 1 := by
    intro n c
    induction n with
    | zero => simp
    | succ n ih => rw [ofFn_prod_succ, ih, Fin.prod_univ_succ, smul_mul_smul_comm, one_mul]
  rw [chernChar, expForm]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [h4, h1]

/-- The expansion for scalar forms. -/
theorem expForm_expand (Θ μ : Fin m × Fin 2 → Fin m × Fin 2 → ℝ) :
    ((expForm m (fun q q' => Θ q q' + μ q q') : ℝ) : ℂ) = ∑ S : Finset (Fin m), ∑ σ,
      co (fun q q' => ((μ q q' : ℝ) : ℂ)) S σ *
        ((expForm (en S).length fun q q' => Θ (σ (emb S q)) (σ (emb S q')) : ℝ) : ℂ) := by
  have h1 : IsStarProjection (1 : ℂ →L[ℂ] ℂ) := IsStarProjection.one _
  have h2 := chernChar_expand h1 (X := fun q q' => ((Θ q q' : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ))
    (fun q q' => mul_one _) fun q q' => ((μ q q' : ℝ) : ℂ)
  simp only [expForm_eq]
  rw [← h2]
  congr 1
  funext q q'
  rw [ofReal_add]
  ext
  simp [add_mul]

end Expand

end CycleChern

namespace CycleChern

/-! ### A curvature plus a scalar -/

/-! ### The mean over the fluxes -/

section Mean

theorem ofFn_continuous {B : Type*} [NormedRing B] {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    {X : Fin n → Y → B} (h : ∀ i, Continuous (X i)) : Continuous fun y => (List.ofFn fun i => X i y).prod := by
  induction n with
  | zero => simpa using continuous_const
  | succ n ih =>
    simp only [ofFn_prod_succ]
    exact (h 0).mul (ih fun i => h i.succ)

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem bil_op : Bil (F →L[ℂ] F) := bilin_comp (V₁ := F) (V₂ := F) (V₃ := F)

/-- The Chern character of a bilinear map is an alternating form. -/
theorem exists_form {T : Type*} [AddCommGroup T] [Module ℝ T] (G : Submodule ℂ F) [G.HasOrthogonalProjection]
    (Ω : T →ₗ[ℝ] T →ₗ[ℝ] F →L[ℂ] F) (m : ℕ) :
    ∃ A : T [⋀^Fin m × Fin 2]→ₗ[ℝ] ℂ, ∀ v, A v = chernChar G m fun q q' => Ω (v q) (v q') := by
  obtain ⟨M, hM⟩ := exists_mult (bil_op (F := F)) (fun _ : Fin m => Ω) ((trL G).restrictScalars ℝ)
  refine ⟨((1 / (2 ^ m * m.factorial : ℂ)) • LinearMap.id : ℂ →ₗ[ℂ] ℂ).restrictScalars ℝ |>.compAlternatingMap
    (MultilinearMap.alternatization M), fun v => ?_⟩
  rw [LinearMap.compAlternatingMap_apply, MultilinearMap.alternatization_apply, chernChar]
  change (1 / (2 ^ m * m.factorial : ℂ)) * _ = _
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [MultilinearMap.domDomCongr_apply, Units.smul_def, zsmul_eq_mul, hM]
  rfl

/-- The trace of `X` over the range of `P`. -/
def trP (P X : F →L[ℂ] F) : ℂ := trOn (rg P) X

variable {L : Type} [Fintype L] [DecidableEq L] {V : (L → ℝ) → F →L[ℂ] F}

section Cont

variable (hV : ContDiff ℝ ∞ V)
include hV

theorem chern_cont {Y : Type*} [TopologicalSpace Y] {c a b : Y → L → ℝ} (hc : Continuous c) (ha : Continuous a)
    (hb : Continuous b) : Continuous fun y => chern V (c y) (a y) (b y) := by
  have h1 : Continuous fun y => fderiv ℝ V (c y) := (hV.continuous_fderiv (by simp)).comp hc
  have h2 : Continuous fun y => fderiv ℝ V (c y) (a y) := h1.clm_apply ha
  have h3 : Continuous fun y => fderiv ℝ V (c y) (b y) := h1.clm_apply hb
  have h4 : Continuous fun y => V (c y) := hV.continuous.comp hc
  have h5 : Continuous fun y => V (c y) * (fderiv ℝ V (c y) (a y) * fderiv ℝ V (c y) (b y) -
      fderiv ℝ V (c y) (b y) * fderiv ℝ V (c y) (a y)) * V (c y) := (h4.mul ((h2.mul h3).sub (h3.mul h2))).mul h4
  exact h5.const_smul (I / (2 * Real.pi) : ℂ)

variable (hP : ∀ c, IsStarProjection (V c))
  (hf : ∀ c, FiniteDimensional ℂ (LinearMap.range (V c : F →ₗ[ℂ] F)))
include hP hf

theorem trOn_continuous : Continuous fun x : (L → ℝ) × (F →L[ℂ] F) => trP (V x.1) x.2 := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  exact (contDiffAt_trOn (n := ∞) (Φ := fun x : (L → ℝ) × (F →L[ℂ] F) => V x.1)
    (Filter.Eventually.of_forall fun x => hP x.1) (hf x.1) (hV.contDiffAt.comp x contDiffAt_fst)
    contDiffAt_snd).continuousAt

theorem chernChar_continuous {Y : Type*} [TopologicalSpace Y] {c : Y → L → ℝ} (hc : Continuous c) {m : ℕ}
    {X : Y → Fin m × Fin 2 → Fin m × Fin 2 → F →L[ℂ] F} (hX : ∀ q q', Continuous fun y => X y q q') :
    Continuous fun y => chernChar (rg (V (c y))) m (X y) := by
  have h1 : ∀ σ : Equiv.Perm (Fin m × Fin 2), Continuous fun y =>
      trP (V (c y)) (List.ofFn fun i : Fin m => X y (σ (i, 0)) (σ (i, 1))).prod := fun σ => by
    have h2 : Continuous fun y => (List.ofFn fun i : Fin m => X y (σ (i, 0)) (σ (i, 1))).prod :=
      ofFn_continuous fun i => hX _ _
    have h4 := trOn_continuous hV hP hf
    have h5 := hc.prodMk h2
    have h6 := h4.comp h5
    exact h6
  have h3 : Continuous fun y => ∑ σ : Equiv.Perm (Fin m × Fin 2), (Equiv.Perm.sign σ : ℂ) *
      trP (V (c y)) (List.ofFn fun i : Fin m => X y (σ (i, 0)) (σ (i, 1))).prod :=
    continuous_finsetSum _ fun σ _ => (continuous_const (y := (Equiv.Perm.sign σ : ℂ))).mul (h1 σ)
  have h7 := (continuous_const (X := Y) (y := (1 / (2 ^ m * m.factorial : ℂ)))).mul h3
  have h8 : (fun y => chernChar (rg (V (c y))) m (X y)) = fun y => (1 / (2 ^ m * m.factorial : ℂ)) *
      ∑ σ : Equiv.Perm (Fin m × Fin 2), (Equiv.Perm.sign σ : ℂ) *
        trP (V (c y)) (List.ofFn fun i : Fin m => X y (σ (i, 0)) (σ (i, 1))).prod := by
    funext y
    unfold chernChar trP
    rfl
  rw [h8]
  exact h7

end Cont

/-- The cube in the coordinates `J` and the remaining ones. -/
theorem cube_split {I : Type} [Fintype I] (J : I → L) (hJ : Function.Injective J) {f : (L → ℝ) → ℂ}
    (hf : Continuous f) : ∃ w : ({l // l ∉ Set.range J} → ℝ) → L → ℝ,
      ∫ u in Icc (0 : L → ℝ) 1, f u = ∫ s in Icc (0 : {l // l ∉ Set.range J} → ℝ) 1,
        ∫ t in Icc (0 : I → ℝ) 1, f (w s + ∑ q, t q • Pi.single (J q) 1) := by
  classical
  let e : I ⊕ {l // l ∉ Set.range J} ≃ L :=
    (Equiv.sumCongr (Equiv.ofInjective J hJ) (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range J))
  have he1 : ∀ q, e (.inl q) = J q := fun q => rfl
  have he2 : ∀ l, e (.inr l) = l.1 := fun l => rfl
  let Φ : (I → ℝ) × ({l // l ∉ Set.range J} → ℝ) ≃ᵐ (L → ℝ) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)).symm.trans (MeasurableEquiv.piCongrLeft (fun _ : L => ℝ) e)
  have hΦ : MeasurePreserving Φ := (volume_measurePreserving_piCongrLeft (fun _ => ℝ) e).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ => ℝ))
  have h1 : ∀ x q, Φ x (J q) = x.1 q := fun x q => by
    have := Equiv.piCongrLeft_apply_apply (fun _ : L => ℝ) e
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)).symm x) (.inl q)
    exact this
  have h2 : ∀ x l, Φ x (l : {l // l ∉ Set.range J}).1 = x.2 l := fun x l => by
    have := Equiv.piCongrLeft_apply_apply (fun _ : L => ℝ) e
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)).symm x) (.inr l)
    exact this
  have h3 : Φ ⁻¹' Icc 0 1 = Icc 0 1 ×ˢ Icc 0 1 := by
    ext x
    constructor
    · intro hx
      refine ⟨⟨fun q => ?_, fun q => ?_⟩, ⟨fun l => ?_, fun l => ?_⟩⟩
      · have := hx.1 (J q); rwa [h1] at this
      · have := hx.2 (J q); rwa [h1] at this
      · have := hx.1 l.1; rwa [h2] at this
      · have := hx.2 l.1; rwa [h2] at this
    · rintro ⟨h4, h5⟩
      refine ⟨fun l => ?_, fun l => ?_⟩
      · by_cases hl : l ∈ Set.range J
        · obtain ⟨q, rfl⟩ := hl
          rw [h1]; exact h4.1 q
        · rw [h2 x ⟨l, hl⟩]; exact h5.1 ⟨l, hl⟩
      · by_cases hl : l ∈ Set.range J
        · obtain ⟨q, rfl⟩ := hl
          rw [h1]; exact h4.2 q
        · rw [h2 x ⟨l, hl⟩]; exact h5.2 ⟨l, hl⟩
  refine ⟨fun s => Φ (0, s), ?_⟩
  have h4 : ∀ t s, Φ (t, s) = Φ (0, s) + ∑ q, t q • Pi.single (J q) 1 := by
    intro t s
    funext l
    rw [Pi.add_apply, Finset.sum_apply]
    by_cases hl : l ∈ Set.range J
    · obtain ⟨q, rfl⟩ := hl
      rw [h1, h1, Finset.sum_eq_single q]
      · simp
      · intro q' _ hq'
        have : J q ≠ J q' := fun h => hq' (hJ h).symm
        simp [this]
      · simp
    · rw [h2 (t, s) ⟨l, hl⟩, h2 (0, s) ⟨l, hl⟩, Finset.sum_eq_zero]
      · simp
      · intro q _
        have : l ≠ J q := fun h => hl ⟨q, h.symm⟩
        simp [this]
  have hc : Continuous Φ := by
    refine continuous_pi fun l => ?_
    by_cases hl : l ∈ Set.range J
    · obtain ⟨q, rfl⟩ := hl
      simp only [h1]; fun_prop
    · simp only [fun x => h2 x ⟨l, hl⟩]; fun_prop
  have h5 : IntegrableOn (fun x => f (Φ x)) (Icc 0 1 ×ˢ Icc 0 1)
      (volume : Measure ((I → ℝ) × ({l // l ∉ Set.range J} → ℝ))) :=
    (hf.comp hc).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [← hΦ.setIntegral_preimage_emb Φ.measurableEmbedding f (Icc 0 1), h3]
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h5
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ h5]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s =>
    integral_congr_ae (Filter.Eventually.of_forall fun t => ?_))
  exact congrArg f (h4 t s)

/-- The unit cube has the volume one. -/
theorem cube_const (I : Type) [Fintype I] (c : ℂ) : ∫ _ in Icc (0 : I → ℝ) 1, c = c := by
  rw [setIntegral_const, Measure.real, Real.volume_Icc_pi]
  simp

section Value

variable (hV : ContDiff ℝ ∞ V) (hP : ∀ c, IsStarProjection (V c))
  (hf : ∀ c, FiniteDimensional ℂ (LinearMap.range (V c : F →ₗ[ℂ] F)))
include hV hP hf

variable (V) in
/-- The form `chern` as a bilinear map. -/
def chernB (c : L → ℝ) : (L → ℝ) →ₗ[ℝ] (L → ℝ) →ₗ[ℝ] F →L[ℂ] F :=
  LinearMap.mk₂ ℝ (chern V c) (HigherGenus.chern_add_left V c)
    (fun r u v => (HigherGenus.chern_smul_left V c r u v).trans (Complex.coe_smul r _))
    (fun u v v' => by
      rw [HigherGenus.chern_swap, HigherGenus.chern_add_left, HigherGenus.chern_swap _ _ u v,
        HigherGenus.chern_swap _ _ u v', neg_add, neg_neg, neg_neg])
    (fun r u v => by
      rw [HigherGenus.chern_swap, HigherGenus.chern_smul_left, HigherGenus.chern_swap _ _ u v, smul_neg, neg_neg,
        Complex.coe_smul])

variable {K : ℂ} {S : (L → ℝ) →ₗ[ℝ] (L → ℝ) →ₗ[ℝ] ℝ}

theorem mean_basic {m : ℕ} (hmean : ∀ (c₀ : L → ℝ) (J : Fin m × Fin 2 → L), Function.Injective J →
      ∫ t : Fin m × Fin 2 → ℝ in Icc 0 1, chernChar (rg (V (c₀ + ∑ q, t q • Pi.single (J q) 1))) m
        (fun q q' => chern V (c₀ + ∑ q, t q • Pi.single (J q) 1) (Pi.single (J q) 1) (Pi.single (J q') 1)) =
      K * expForm m fun q q' => S (Pi.single (J q) 1) (Pi.single (J q') 1))
    (c₀ : L → ℝ) (a : Fin m × Fin 2 → L → ℝ) :
    ∫ u in Icc (0 : L → ℝ) 1, chernChar (rg (V (c₀ + u))) m (fun q q' => chern V (c₀ + u) (a q) (a q')) =
      K * expForm m fun q q' => S (a q) (a q') := by
  choose A hA using fun u : L → ℝ => exists_form (rg (V (c₀ + u))) (chernB V (c₀ + u)) m
  have hA' : ∀ u v, A u v = chernChar (rg (V (c₀ + u))) m fun q q' => chern V (c₀ + u) (v q) (v q') := hA
  have hcont : ∀ v, Continuous fun u => A u v := fun v => by
    simp only [hA']
    exact chernChar_continuous hV hP hf (continuous_const.add continuous_id) fun q q' =>
      chern_cont hV (continuous_const.add continuous_id) continuous_const continuous_const
  have hint : ∀ v, IntegrableOn (fun u => A u v) (Icc 0 1) := fun v =>
    (hcont v).continuousOn.integrableOn_compact isCompact_Icc
  let A₁ : (L → ℝ) [⋀^Fin m × Fin 2]→ₗ[ℝ] ℂ :=
    { toFun := fun v => ∫ u in Icc (0 : L → ℝ) 1, A u v
      map_update_add' := by
        intro hdec v i x y
        obtain rfl : hdec = instDecidableEqProd := Subsingleton.elim _ _
        simp only [AlternatingMap.map_update_add]
        exact integral_add (hint _) (hint _)
      map_update_smul' := by
        intro hdec v i r x
        obtain rfl : hdec = instDecidableEqProd := Subsingleton.elim _ _
        simp only [AlternatingMap.map_update_smul]
        exact integral_smul _ _
      map_eq_zero_of_eq' := by
        intro v i j h hij
        simp only [fun u => (A u).map_eq_zero_of_eq v h hij, integral_zero] }
  obtain ⟨A₂, hA₂⟩ := exists_form (rg (1 : ℂ →L[ℂ] ℂ))
    (LinearMap.mk₂ ℝ (fun u v => ((S u v : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ))
      (fun u u' v => by ext; simp) (fun r u v => by ext; simp)
      (fun u v v' => by ext; simp) (fun r u v => by ext; simp)) m
  have hA₂' : ∀ v, A₂ v = expForm m fun q q' => S (v q) (v q') := fun v => (hA₂ v).trans (expForm_eq _).symm
  let A₃ : (L → ℝ) [⋀^Fin m × Fin 2]→ₗ[ℝ] ℂ :=
    ((K • LinearMap.id : ℂ →ₗ[ℂ] ℂ).restrictScalars ℝ).compAlternatingMap A₂
  have hA₃ : ∀ v, A₃ v = K * expForm m fun q q' => S (v q) (v q') := fun v => by
    rw [← hA₂']; rfl
  have key : A₁ = A₃ := by
    refine Module.Basis.ext_alternating (Pi.basisFun ℝ L) fun J hJ => ?_
    simp only [Pi.basisFun_apply]
    rw [hA₃]
    change ∫ u in Icc (0 : L → ℝ) 1, A u _ = _
    obtain ⟨w, hw⟩ := cube_split J hJ (hcont fun q => Pi.single (J q) 1)
    rw [hw]
    have h1 : ∀ s, ∫ t in Icc (0 : Fin m × Fin 2 → ℝ) 1,
        A (w s + ∑ q, t q • Pi.single (J q) 1) (fun q => Pi.single (J q) 1) =
          K * expForm m fun q q' => S (Pi.single (J q) 1) (Pi.single (J q') 1) := fun s => by
      rw [← hmean (c₀ + w s) J hJ]
      simp only [hA', add_assoc]
    simp only [h1, cube_const]
  have h2 := congrArg (fun T : (L → ℝ) [⋀^Fin m × Fin 2]→ₗ[ℝ] ℂ => T a) key
  refine Eq.trans ?_ (h2.trans (hA₃ a))
  change _ = ∫ u in Icc (0 : L → ℝ) 1, A u a
  simp only [hA']

/-- **The mean over the fluxes** of the Chern character of the curvature plus a scalar. -/
theorem mean_twisted (hmean : ∀ (m : ℕ) (c₀ : L → ℝ) (J : Fin m × Fin 2 → L), Function.Injective J →
      ∫ t : Fin m × Fin 2 → ℝ in Icc 0 1, chernChar (rg (V (c₀ + ∑ q, t q • Pi.single (J q) 1))) m
        (fun q q' => chern V (c₀ + ∑ q, t q • Pi.single (J q) 1) (Pi.single (J q) 1) (Pi.single (J q') 1)) =
      K * expForm m fun q q' => S (Pi.single (J q) 1) (Pi.single (J q') 1))
    {m : ℕ} (c₀ : L → ℝ) (a : Fin m × Fin 2 → L → ℝ) (μ : Fin m × Fin 2 → Fin m × Fin 2 → ℝ) :
    ∫ u in Icc (0 : L → ℝ) 1, chernChar (rg (V (c₀ + u))) m
        (fun q q' => chern V (c₀ + u) (a q) (a q') + ((μ q q' : ℝ) : ℂ) • V (c₀ + u)) =
      K * expForm m fun q q' => S (a q) (a q') + μ q q' := by
  have hcont : ∀ (n : ℕ) (b : Fin n × Fin 2 → L → ℝ), IntegrableOn (fun u => chernChar (rg (V (c₀ + u))) n
      fun q q' => chern V (c₀ + u) (b q) (b q')) (Icc 0 1) := fun n b => by
    refine (chernChar_continuous hV hP hf (continuous_const.add continuous_id) fun q q' =>
      chern_cont hV (continuous_const.add continuous_id) continuous_const
        continuous_const).continuousOn.integrableOn_compact isCompact_Icc
  have h1 : ∀ u, chernChar (rg (V (c₀ + u))) m
        (fun q q' => chern V (c₀ + u) (a q) (a q') + ((μ q q' : ℝ) : ℂ) • V (c₀ + u)) =
      ∑ S : Finset (Fin m), ∑ σ, co (fun q q' => ((μ q q' : ℝ) : ℂ)) S σ *
        chernChar (rg (V (c₀ + u))) (en S).length fun q q' =>
          chern V (c₀ + u) (a (σ (emb S q))) (a (σ (emb S q'))) := fun u =>
    chernChar_expand (hP _) (X := fun q q' => chern V (c₀ + u) (a q) (a q'))
      (fun q q' => (HigherGenus.mul_chern _ (hP _).isIdempotentElem.eq _ _).2) _
  simp only [h1]
  rw [integral_finsetSum _ fun S _ => integrable_finsetSum _ fun σ _ => (hcont _ _).const_mul _,
    expForm_expand, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [integral_finsetSum _ fun σ _ => (hcont _ _).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_const_mul, mean_basic hV hP hf (hmean _) c₀ fun q => a (σ (emb T q))]
  ring

end Value

end Mean

end CycleChern

namespace CycleChern

/-! ### A curvature plus a scalar -/

/-! ### Differential forms on the parameters -/

section Forms

variable {R : RefSurface} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (R ι κ) in
/-- Functions of the parameters. -/
abbrev Fun0 : Type := (ι → ℝ) → (κ → R.X) → ℝ

variable (R ι κ) in
/-- One-forms on the parameters. -/
abbrev Form1 : Type := (ι → ℝ) → (κ → R.X) → Tan ι κ →L[ℝ] ℝ

variable (R ι κ) in
/-- Two-forms on the parameters. -/
abbrev Form2 : Type := (ι → ℝ) → (κ → R.X) → Tan ι κ →L[ℝ] Tan ι κ →L[ℝ] ℝ

variable (ι) in
/-- The parameters in the charts `χ`. -/
abbrev dm (χ : κ → OpenPartialHomeomorph R.X ℂ) : Set (Tan ι κ) := univ ×ˢ tg χ

theorem dm_open (χ : κ → OpenPartialHomeomorph R.X ℂ) : IsOpen (dm ι χ) := isOpen_univ.prod (tg_open χ)

/-- A function in charts. -/
def w0 {E : Type*} (U : (ι → ℝ) → (κ → R.X) → E) (χ : κ → OpenPartialHomeomorph R.X ℂ) (p : Tan ι κ) : E :=
  U p.1 (pt χ p.2)

/-- The values of a one-form in charts. -/
def w1 (α : Form1 R ι κ) (χ : κ → OpenPartialHomeomorph R.X ℂ) (v p : Tan ι κ) : ℝ :=
  α p.1 (pt χ p.2) (tanMap χ (pt χ p.2) v)

/-- The values of a two-form in charts. -/
def w2 (Ω : Form2 R ι κ) (χ : κ → OpenPartialHomeomorph R.X ℂ) (u v p : Tan ι κ) : ℝ :=
  Ω p.1 (pt χ p.2) (tanMap χ (pt χ p.2) u) (tanMap χ (pt χ p.2) v)

/-- Smooth functions. -/
def Sm (U : Fun0 R ι κ) : Prop :=
  ∀ χ : κ → OpenPartialHomeomorph R.X ℂ, (∀ j, HolChart (χ j)) → ContDiffOn ℝ ∞ (w0 U χ) (dm ι χ)

/-- Periodic closed one-forms. -/
structure Cl (α : Form1 R ι κ) : Prop where
  per : ∀ i t y, α (t + Pi.single i 1) y = α t y
  smooth : ∀ χ : κ → OpenPartialHomeomorph R.X ℂ, (∀ j, HolChart (χ j)) → ∀ v,
    ContDiffOn ℝ ∞ (w1 α χ v) (dm ι χ)
  closed : ∀ χ : κ → OpenPartialHomeomorph R.X ℂ, (∀ j, HolChart (χ j)) → ∀ p ∈ dm ι χ, ∀ u v,
    fderiv ℝ (w1 α χ v) p u = fderiv ℝ (w1 α χ u) p v

/-- Periodic closed two-forms. -/
structure Cl2 (Ω : Form2 R ι κ) : Prop where
  per : ∀ i t y, Ω (t + Pi.single i 1) y = Ω t y
  anti : ∀ t y u v, Ω t y u v = -Ω t y v u
  smooth : ∀ χ : κ → OpenPartialHomeomorph R.X ℂ, (∀ j, HolChart (χ j)) → ∀ u v,
    ContDiffOn ℝ ∞ (w2 Ω χ u v) (dm ι χ)
  closed : ∀ χ : κ → OpenPartialHomeomorph R.X ℂ, (∀ j, HolChart (χ j)) → ∀ p ∈ dm ι χ, ∀ u v w,
    fderiv ℝ (w2 Ω χ v w) p u + fderiv ℝ (w2 Ω χ w u) p v + fderiv ℝ (w2 Ω χ u v) p w = 0

/-- The two-form is the exterior derivative of the periodic one-form `l`. -/
structure Ex (Ω : Form2 R ι κ) (l : Form1 R ι κ) : Prop where
  per : ∀ i t y, l (t + Pi.single i 1) y = l t y
  smooth : ∀ χ : κ → OpenPartialHomeomorph R.X ℂ, (∀ j, HolChart (χ j)) → ∀ v,
    ContDiffOn ℝ ∞ (w1 l χ v) (dm ι χ)
  eq : ∀ χ : κ → OpenPartialHomeomorph R.X ℂ, (∀ j, HolChart (χ j)) → ∀ p ∈ dm ι χ, ∀ u v,
    w2 Ω χ u v p = fderiv ℝ (w1 l χ v) p u - fderiv ℝ (w1 l χ u) p v

theorem diffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {χ : κ → OpenPartialHomeomorph R.X ℂ}
    {f : Tan ι κ → E} (h : ContDiffOn ℝ ∞ f (dm ι χ)) {p : Tan ι κ} (hp : p ∈ dm ι χ) : DifferentiableAt ℝ f p :=
  (h.contDiffAt ((dm_open χ).mem_nhds hp)).differentiableAt (by simp)

/-! #### Linear combinations -/

theorem Cl.zero : Cl (0 : Form1 R ι κ) where
  per _ _ _ := rfl
  smooth χ _ v := contDiffOn_const (c := (0 : ℝ))
  closed χ _ p _ u v := by
    have h : ∀ v, w1 (0 : Form1 R ι κ) χ v = fun _ => 0 := fun v => rfl
    rw [h, h]; simp

theorem w1_add (α α' : Form1 R ι κ) (χ : κ → OpenPartialHomeomorph R.X ℂ) (v : Tan ι κ) :
    w1 (α + α') χ v = fun p => w1 α χ v p + w1 α' χ v p := rfl

theorem w1_smul (c : ℝ) (α : Form1 R ι κ) (χ : κ → OpenPartialHomeomorph R.X ℂ) (v : Tan ι κ) :
    w1 (c • α) χ v = fun p => c * w1 α χ v p := rfl

theorem w2_add (Ω Ω' : Form2 R ι κ) (χ : κ → OpenPartialHomeomorph R.X ℂ) (u v : Tan ι κ) :
    w2 (Ω + Ω') χ u v = fun p => w2 Ω χ u v p + w2 Ω' χ u v p := rfl

theorem w2_smul (c : ℝ) (Ω : Form2 R ι κ) (χ : κ → OpenPartialHomeomorph R.X ℂ) (u v : Tan ι κ) :
    w2 (c • Ω) χ u v = fun p => c * w2 Ω χ u v p := rfl

theorem Cl.add {α α' : Form1 R ι κ} (h : Cl α) (h' : Cl α') : Cl (α + α') where
  per i t y := congrArg₂ (· + ·) (h.per i t y) (h'.per i t y)
  smooth χ hχ v := (h.smooth χ hχ v).add (h'.smooth χ hχ v)
  closed χ hχ p hp u v := by
    rw [w1_add, w1_add, fderiv_fun_add (diffAt (h.smooth χ hχ v) hp) (diffAt (h'.smooth χ hχ v) hp),
      fderiv_fun_add (diffAt (h.smooth χ hχ u) hp) (diffAt (h'.smooth χ hχ u) hp),
      ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, h.closed χ hχ p hp u v,
      h'.closed χ hχ p hp u v]

theorem Cl.smul (c : ℝ) {α : Form1 R ι κ} (h : Cl α) : Cl (c • α) where
  per i t y := congrArg (c • ·) (h.per i t y)
  smooth χ hχ v := contDiffOn_const.mul (h.smooth χ hχ v)
  closed χ hχ p hp u v := by
    rw [w1_smul, w1_smul, fderiv_const_mul (diffAt (h.smooth χ hχ v) hp),
      fderiv_const_mul (diffAt (h.smooth χ hχ u) hp), ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply, h.closed χ hχ p hp u v]

theorem Cl.sum {A : Type*} (s : Finset A) {α : A → Form1 R ι κ} (h : ∀ a ∈ s, Cl (α a)) :
    Cl (∑ a ∈ s, α a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Cl.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem Cl2.zero : Cl2 (0 : Form2 R ι κ) where
  per _ _ _ := rfl
  anti t y u v := by simp
  smooth χ _ u v := contDiffOn_const (c := (0 : ℝ))
  closed χ _ p _ u v w := by
    have h : ∀ u v, w2 (0 : Form2 R ι κ) χ u v = fun _ => 0 := fun u v => rfl
    rw [h, h, h]; simp

theorem Cl2.add {Ω Ω' : Form2 R ι κ} (h : Cl2 Ω) (h' : Cl2 Ω') : Cl2 (Ω + Ω') where
  per i t y := by
    change Ω (t + Pi.single i 1) y + Ω' (t + Pi.single i 1) y = Ω t y + Ω' t y
    rw [h.per, h'.per]
  anti t y u v := by
    change Ω t y u v + Ω' t y u v = -(Ω t y v u + Ω' t y v u)
    rw [h.anti t y u v, h'.anti t y u v]; ring
  smooth χ hχ u v := (h.smooth χ hχ u v).add (h'.smooth χ hχ u v)
  closed χ hχ p hp u v w := by
    have e : ∀ u v, fderiv ℝ (w2 (Ω + Ω') χ u v) p = fderiv ℝ (w2 Ω χ u v) p + fderiv ℝ (w2 Ω' χ u v) p :=
      fun u v => by rw [w2_add, fderiv_fun_add (diffAt (h.smooth χ hχ u v) hp) (diffAt (h'.smooth χ hχ u v) hp)]
    rw [e, e, e]
    simp only [ContinuousLinearMap.add_apply]
    linear_combination h.closed χ hχ p hp u v w + h'.closed χ hχ p hp u v w

theorem Cl2.smul (c : ℝ) {Ω : Form2 R ι κ} (h : Cl2 Ω) : Cl2 (c • Ω) where
  per i t y := by
    change c • Ω (t + Pi.single i 1) y = c • Ω t y
    rw [h.per]
  anti t y u v := by
    change c * Ω t y u v = -(c * Ω t y v u)
    rw [h.anti t y u v]; ring
  smooth χ hχ u v := contDiffOn_const.mul (h.smooth χ hχ u v)
  closed χ hχ p hp u v w := by
    have e : ∀ u v, fderiv ℝ (w2 (c • Ω) χ u v) p = c • fderiv ℝ (w2 Ω χ u v) p :=
      fun u v => by rw [w2_smul, fderiv_const_mul (diffAt (h.smooth χ hχ u v) hp)]
    rw [e, e, e]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    linear_combination c * h.closed χ hχ p hp u v w

theorem Cl2.sum {A : Type*} (s : Finset A) {Ω : A → Form2 R ι κ} (h : ∀ a ∈ s, Cl2 (Ω a)) :
    Cl2 (∑ a ∈ s, Ω a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Cl2.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem Ex.zero : Ex (0 : Form2 R ι κ) 0 where
  per _ _ _ := rfl
  smooth χ _ v := contDiffOn_const (c := (0 : ℝ))
  eq χ _ p _ u v := by
    have h : ∀ v, w1 (0 : Form1 R ι κ) χ v = fun _ => 0 := fun v => rfl
    rw [h, h]; simp [w2]

theorem Ex.add {Ω Ω' : Form2 R ι κ} {l l' : Form1 R ι κ} (h : Ex Ω l) (h' : Ex Ω' l') : Ex (Ω + Ω') (l + l') where
  per i t y := congrArg₂ (· + ·) (h.per i t y) (h'.per i t y)
  smooth χ hχ v := (h.smooth χ hχ v).add (h'.smooth χ hχ v)
  eq χ hχ p hp u v := by
    have e : ∀ v, fderiv ℝ (w1 (l + l') χ v) p = fderiv ℝ (w1 l χ v) p + fderiv ℝ (w1 l' χ v) p :=
      fun v => by rw [w1_add, fderiv_fun_add (diffAt (h.smooth χ hχ v) hp) (diffAt (h'.smooth χ hχ v) hp)]
    rw [e, e]
    change w2 Ω χ u v p + w2 Ω' χ u v p = _
    simp only [ContinuousLinearMap.add_apply]
    rw [h.eq χ hχ p hp, h'.eq χ hχ p hp]; ring

theorem Ex.smul (c : ℝ) {Ω : Form2 R ι κ} {l : Form1 R ι κ} (h : Ex Ω l) : Ex (c • Ω) (c • l) where
  per i t y := congrArg (c • ·) (h.per i t y)
  smooth χ hχ v := contDiffOn_const.mul (h.smooth χ hχ v)
  eq χ hχ p hp u v := by
    have e : ∀ v, fderiv ℝ (w1 (c • l) χ v) p = c • fderiv ℝ (w1 l χ v) p :=
      fun v => by rw [w1_smul, fderiv_const_mul (diffAt (h.smooth χ hχ v) hp)]
    rw [e, e]
    change c * w2 Ω χ u v p = _
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [h.eq χ hχ p hp]; ring

theorem Ex.sum {A : Type*} (s : Finset A) {Ω : A → Form2 R ι κ} {l : A → Form1 R ι κ} (h : ∀ a ∈ s, Ex (Ω a) (l a)) :
    Ex (∑ a ∈ s, Ω a) (∑ a ∈ s, l a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Ex.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-! #### Wedge products and differentials -/

/-- `α ∧ α'`. -/
def wd (α α' : Form1 R ι κ) : Form2 R ι κ := fun t y =>
  (α t y).smulRight (α' t y) - (α' t y).smulRight (α t y)

theorem wd_apply (α α' : Form1 R ι κ) (t : ι → ℝ) (y : κ → R.X) (u v : Tan ι κ) :
    wd α α' t y u v = α t y u * α' t y v - α' t y u * α t y v := rfl

theorem w2_wd (α α' : Form1 R ι κ) (χ : κ → OpenPartialHomeomorph R.X ℂ) (u v : Tan ι κ) :
    w2 (wd α α') χ u v = fun p => w1 α χ u p * w1 α' χ v p - w1 α' χ u p * w1 α χ v p := rfl

theorem Cl2.wd {α α' : Form1 R ι κ} (h : Cl α) (h' : Cl α') : Cl2 (wd α α') where
  per i t y := by rw [CycleChern.wd, CycleChern.wd, h.per, h'.per]
  anti t y u v := by rw [wd_apply, wd_apply]; ring
  smooth χ hχ u v := ((h.smooth χ hχ u).mul (h'.smooth χ hχ v)).sub ((h'.smooth χ hχ u).mul (h.smooth χ hχ v))
  closed χ hχ p hp u v w := by
    have d1 := fun v => diffAt (h.smooth χ hχ v) hp
    have d2 := fun v => diffAt (h'.smooth χ hχ v) hp
    have e : ∀ u v x, fderiv ℝ (w2 (CycleChern.wd α α') χ u v) p x =
        (w1 α χ u p * fderiv ℝ (w1 α' χ v) p x + w1 α' χ v p * fderiv ℝ (w1 α χ u) p x) -
          (w1 α' χ u p * fderiv ℝ (w1 α χ v) p x + w1 α χ v p * fderiv ℝ (w1 α' χ u) p x) := by
      intro u v x
      have k := (((d1 u).hasFDerivAt.mul (d2 v).hasFDerivAt).sub ((d2 u).hasFDerivAt.mul (d1 v).hasFDerivAt)).fderiv
      rw [w2_wd]
      exact congrArg (fun T : Tan ι κ →L[ℝ] ℝ => T x) k
    rw [e, e, e]
    have c1 := h.closed χ hχ p hp
    have c2 := h'.closed χ hχ p hp
    rw [c1 u v, c1 u w, c1 v w, c2 u v, c2 u w, c2 v w]
    ring

/-- The differential of a function. -/
def dU (U : Fun0 R ι κ) : Form1 R ι κ := fun t y =>
  fderiv ℝ (w0 U fun j => chartAt ℂ (y j)) (t, fun j => chartAt ℂ (y j) (y j))

theorem mem_dm (t : ι → ℝ) (y : κ → R.X) : ((t, fun j => chartAt ℂ (y j) (y j)) : Tan ι κ) ∈
    dm ι fun j => chartAt ℂ (y j) :=
  ⟨mem_univ _, fun j _ => (chartAt ℂ (y j)).map_source (mem_chart_source ℂ _)⟩

theorem pt_chartAt (y : κ → R.X) : pt (fun j => chartAt ℂ (y j)) (fun j => chartAt ℂ (y j) (y j)) = y :=
  funext fun j => (chartAt ℂ (y j)).left_inv (mem_chart_source ℂ _)

theorem w1_dU {U : Fun0 R ι κ} (hU : Sm U) {χ : κ → OpenPartialHomeomorph R.X ℂ} (hχ : ∀ j, HolChart (χ j))
    {p : Tan ι κ} (hp : p ∈ dm ι χ) (v : Tan ι κ) : w1 (dU U) χ v p = fderiv ℝ (w0 U χ) p v := by
  refine (chain hχ (U := U) hp.2 ?_ v).symm
  exact diffAt (hU _ fun j => holChart_chartAt _) (mem_dm p.1 (pt χ p.2))

theorem Cl.dU {U : Fun0 R ι κ} (hU : Sm U) (hp : ∀ i, ∃ c : ℝ, ∀ t y, U (t + Pi.single i 1) y = U t y + c) :
    Cl (dU U) where
  per i t y := by
    obtain ⟨c, hc⟩ := hp i
    set χ : κ → OpenPartialHomeomorph R.X ℂ := fun j => chartAt ℂ (y j) with hχ
    set z : κ → ℂ := fun j => chartAt ℂ (y j) (y j) with hz
    have h1 : (fun q : Tan ι κ => w0 U χ (q + (Pi.single i 1, 0))) = fun q => w0 U χ q + c := by
      funext q
      change U (q.1 + Pi.single i 1) (pt χ (q.2 + 0)) = _
      rw [hc, add_zero]; rfl
    have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := w0 U χ) (x := ((t, z) : Tan ι κ)) (Pi.single i 1, 0)
    rw [h1, fderiv_add_const] at h2
    change fderiv ℝ (w0 U χ) (t + Pi.single i 1, z) = fderiv ℝ (w0 U χ) (t, z)
    rw [h2]
    congr 1
    exact Prod.ext rfl (add_zero z).symm
  smooth χ hχ v := by
    have h1 : ContDiffOn ℝ ∞ (fun p => fderiv ℝ (w0 U χ) p v) (dm ι χ) :=
      ((hU χ hχ).fderiv_of_isOpen (dm_open χ) (by simp)).clm_apply contDiffOn_const
    exact h1.congr fun p hp => w1_dU hU hχ hp v
  closed χ hχ p hp u v := by
    have h0 := (hU χ hχ).contDiffAt ((dm_open χ).mem_nhds hp)
    have h1 : DifferentiableAt ℝ (fderiv ℝ (w0 U χ)) p :=
      (h0.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    have h2 : ∀ u v, fderiv ℝ (w1 (CycleChern.dU U) χ v) p u = fderiv ℝ (fderiv ℝ (w0 U χ)) p u v := by
      intro u v
      have h3 : w1 (CycleChern.dU U) χ v =ᶠ[𝓝 p] fun q => fderiv ℝ (w0 U χ) q v := by
        filter_upwards [(dm_open χ).mem_nhds hp] with q hq using w1_dU hU hχ hq v
      rw [h3.fderiv_eq, fderiv_clm_apply h1 (differentiableAt_const v)]
      simp
    rw [h2, h2]
    exact (h0.isSymmSndFDerivAt (by simp)) u v

/-- `dφ ∧ α = d(φ α)` for a closed form `α`. -/
theorem Ex.mul {φ : Fun0 R ι κ} (hφ : Sm φ) (hp : ∀ i t y, φ (t + Pi.single i 1) y = φ t y) {α : Form1 R ι κ}
    (h : Cl α) : Ex (CycleChern.wd (CycleChern.dU φ) α) fun t y => φ t y • α t y where
  per i t y := by
    rw [hp, h.per]
  smooth χ hχ v := (hφ χ hχ).mul (h.smooth χ hχ v)
  eq χ hχ p hq u v := by
    have d1 := diffAt (hφ χ hχ) hq
    have d2 := fun v => diffAt (h.smooth χ hχ v) hq
    have e : ∀ v x, fderiv ℝ (w1 (fun t y => φ t y • α t y) χ v) p x =
        w0 φ χ p * fderiv ℝ (w1 α χ v) p x + w1 α χ v p * fderiv ℝ (w0 φ χ) p x := by
      intro v x
      have h1 : w1 (fun t y => φ t y • α t y) χ v = fun p => w0 φ χ p * w1 α χ v p := rfl
      rw [h1, fderiv_fun_mul d1 (d2 v)]
      rfl
    rw [e, e, w2_wd, h.closed χ hχ p hq u v]
    beta_reduce
    rw [w1_dU hφ hχ hq, w1_dU hφ hχ hq]
    ring

/-! #### Stokes -/

/-- **Integrals of cohomologous forms.** -/
theorem stokes_forms {Θ Θ' : Form2 R ι κ} {l : Form1 R ι κ} (h : Cl2 Θ) (h' : Ex (Θ' - Θ) l) (m : ℕ)
    (q : Fin m × Fin 2 ≃ ι ⊕ (κ × Fin 2)) :
    cycleInt R (fun t y => ((expForm m fun i i' => Θ' t y (tanBasis (q i)) (tanBasis (q i')) : ℝ) : ℂ)) =
      cycleInt R (fun t y => ((expForm m fun i i' => Θ t y (tanBasis (q i)) (tanBasis (q i')) : ℝ) : ℂ)) := by
  refine scalar_stokes Θ Θ' l (fun i t y => ⟨h.per i t y, h'.per i t y⟩) h.anti (fun χ hχ => ?_) m q
  intro Θχ lχ
  have s1 : ContDiffOn ℝ ∞ Θχ (dm ι χ) :=
    contDiffOn_clm_apply.2 fun u => contDiffOn_clm_apply.2 fun v => h.smooth χ hχ u v
  have s2 : ContDiffOn ℝ ∞ lχ (dm ι χ) := contDiffOn_clm_apply.2 fun v => h'.smooth χ hχ v
  refine ⟨s1, s2, fun p hp u v w => ?_⟩
  have e1 : ∀ x a b, fderiv ℝ Θχ p x a b = fderiv ℝ (w2 Θ χ a b) p x := by
    intro x a b
    have k1 := (diffAt s1 hp).hasFDerivAt
    have k2 := (k1.clm_apply (hasFDerivAt_const a p)).clm_apply (hasFDerivAt_const b p)
    have k3 : fderiv ℝ (w2 Θ χ a b) p = _ := k2.fderiv
    rw [k3]; simp
  have e2 : ∀ x a, fderiv ℝ lχ p x a = fderiv ℝ (w1 l χ a) p x := by
    intro x a
    have k2 := (diffAt s2 hp).hasFDerivAt.clm_apply (hasFDerivAt_const a p)
    have k3 : fderiv ℝ (w1 l χ a) p = _ := k2.fderiv
    rw [k3]; simp
  refine ⟨?_, ?_⟩
  · rw [e1, e1, e1]
    exact h.closed χ hχ p hp u v w
  · rw [e2, e2]
    have h3 := h'.eq χ hχ p hp u v
    change Θ' _ _ _ _ - Θ _ _ _ _ = _ at h3
    exact (sub_eq_iff_eq_add'.1 h3).trans (add_sub_assoc _ _ _).symm

end Forms

end CycleChern

namespace CycleChern

/-! ### A curvature plus a scalar -/

/-! ### The pins of a product cycle -/

section Pins

variable {R : RefSurface} {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (Z : ProductCycle R k ι)

theorem pins_per (i : ι) (t : ι → ℝ) (y : {j // Z.free j} → R.X) : Z.pins (t + Pi.single i 1) y = Z.pins t y := by
  funext j
  unfold ProductCycle.pins
  split_ifs with h
  · rfl
  · exact Z.x_per j t i

theorem pins_free (t : ι → ℝ) (y : {j // Z.free j} → R.X) {j : Fin k} (hj : Z.free j) :
    Z.pins t y j = y ⟨j, hj⟩ := dif_pos hj

theorem pins_fixed (t : ι → ℝ) (y : {j // Z.free j} → R.X) {j : Fin k} (hj : ¬Z.free j) :
    Z.pins t y j = Z.x j t := dif_neg hj

/-- The coordinate of the pin `j` in the chart `χ'`, as a function on the charts `χ` of the parameters. -/
def pc (χ : {j // Z.free j} → OpenPartialHomeomorph R.X ℂ) (χ' : OpenPartialHomeomorph R.X ℂ) (j : Fin k)
    (q : Tan ι {j // Z.free j}) : ℂ := χ' (Z.pins q.1 (pt χ q.2) j)

variable {Z} {χ : {j // Z.free j} → OpenPartialHomeomorph R.X ℂ} (hχ : ∀ j, HolChart (χ j))
  {χ' : OpenPartialHomeomorph R.X ℂ} (hχ' : HolChart χ') {j : Fin k}

theorem path_smooth (j : Fin k) (hχ' : HolChart χ') {t : ι → ℝ} (h : Z.x j t ∈ χ'.source) :
    ContDiffAt ℝ ∞ (fun t' => χ' (Z.x j t')) t := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ (Z.x j t)) (Z.x j t) := contMDiffAt_extChartAt
  have h2 : ContMDiffAt 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ℂ) ∞ (fun t' => chartAt ℂ (Z.x j t) (Z.x j t')) t :=
    h1.comp t ((Z.x_smooth j) t)
  have h3 : ContDiffAt ℝ ∞ (fun t' => chartAt ℂ (Z.x j t) (Z.x j t')) t := h2.contDiffAt
  have h4 : ContDiffAt ℝ ∞ (fun z => χ' ((chartAt ℂ (Z.x j t)).symm z)) (chartAt ℂ (Z.x j t) (Z.x j t)) :=
    ((trans_analyticAt (holChart_chartAt (Z.x j t)) hχ' (mem_chart_source ℂ _) h).contDiffAt
      (n := ∞)).restrict_scalars ℝ
  have h5 : ContDiffAt ℝ ∞ (fun t' => χ' ((chartAt ℂ (Z.x j t)).symm (chartAt ℂ (Z.x j t) (Z.x j t')))) t :=
    ContDiffAt.comp (g := fun z => χ' ((chartAt ℂ (Z.x j t)).symm z)) t h4 h3
  refine h5.congr_of_eventuallyEq ?_
  have h6 : ∀ᶠ t' in 𝓝 t, Z.x j t' ∈ (chartAt ℂ (Z.x j t)).source :=
    (Z.x_smooth j).continuous.continuousAt.eventually
      ((chartAt ℂ (Z.x j t)).open_source.mem_nhds (mem_chart_source ℂ _))
  filter_upwards [h6] with t' ht'
  rw [(chartAt ℂ (Z.x j t)).left_inv ht']

include hχ

/-- The pins depend continuously on the parameters. -/
theorem pins_ev {p : Tan ι {j // Z.free j}} (hp : p ∈ dm ι χ) (h : Z.pins p.1 (pt χ p.2) j ∈ χ'.source) :
    ∀ᶠ q : Tan ι {j // Z.free j} in 𝓝 p, Z.pins q.1 (pt χ q.2) j ∈ χ'.source := by
  by_cases hj : Z.free j
  · simp only [pins_free Z _ _ hj] at h ⊢
    have h1 : ContinuousAt (fun q : Tan ι {j // Z.free j} => (χ ⟨j, hj⟩).symm (q.2 ⟨j, hj⟩)) p :=
      ContinuousAt.comp (g := (χ ⟨j, hj⟩).symm) (f := fun q : Tan ι {j // Z.free j} => q.2 ⟨j, hj⟩)
        ((χ ⟨j, hj⟩).continuousAt_symm (hp.2 ⟨j, hj⟩ (mem_univ _)))
        ((continuous_apply _).comp continuous_snd).continuousAt
    exact h1.eventually (χ'.open_source.mem_nhds h)
  · simp only [pins_fixed Z _ _ hj] at h ⊢
    exact ((Z.x_smooth j).continuous.comp continuous_fst).continuousAt.eventually (χ'.open_source.mem_nhds h)

include hχ'

theorem pc_smooth {p : Tan ι {j // Z.free j}} (hp : p ∈ dm ι χ) (h : Z.pins p.1 (pt χ p.2) j ∈ χ'.source) :
    ContDiffAt ℝ ∞ (pc Z χ χ' j) p := by
  by_cases hj : Z.free j
  · have h0 : pc Z χ χ' j = fun q => χ' ((χ ⟨j, hj⟩).symm (q.2 ⟨j, hj⟩)) := by
      funext q; rw [pc, pins_free Z _ _ hj]
    rw [pins_free Z _ _ hj] at h
    have ht := hp.2 ⟨j, hj⟩ (mem_univ _)
    have h1 := trans_analyticAt (hχ ⟨j, hj⟩) hχ' ((χ ⟨j, hj⟩).map_target ht) h
    rw [(χ ⟨j, hj⟩).right_inv ht] at h1
    have h2 : ContDiffAt ℝ ∞ (fun z => χ' ((χ ⟨j, hj⟩).symm z)) (p.2 ⟨j, hj⟩) :=
      (h1.contDiffAt (n := ∞)).restrict_scalars ℝ
    rw [h0]
    exact ContDiffAt.comp (g := fun z => χ' ((χ ⟨j, hj⟩).symm z))
      (f := fun q : Tan ι {j // Z.free j} => q.2 ⟨j, hj⟩) p h2 (by fun_prop)
  · have h0 : pc Z χ χ' j = fun q => χ' (Z.x j q.1) := by
      funext q; rw [pc, pins_fixed Z _ _ hj]
    rw [pins_fixed Z _ _ hj] at h
    rw [h0]
    exact ContDiffAt.comp (g := fun t => χ' (Z.x j t)) p (path_smooth j hχ' h) contDiffAt_fst

/-- The velocity of a pin is the derivative of its coordinate. -/
theorem pc_fderiv {p : Tan ι {j // Z.free j}} (hp : p ∈ dm ι χ) (h : Z.pins p.1 (pt χ p.2) j ∈ χ'.source)
    (v : Tan ι {j // Z.free j}) :
    fderiv ℝ (pc Z χ χ' j) p v = Z.pinVel p.1 (pt χ p.2) j χ' (tanMap χ (pt χ p.2) v) := by
  by_cases hj : Z.free j
  · have h0 : pc Z χ χ' j = fun q => χ' ((χ ⟨j, hj⟩).symm (q.2 ⟨j, hj⟩)) := by
      funext q; rw [pc, pins_free Z _ _ hj]
    rw [pins_free Z _ _ hj] at h
    have ht := hp.2 ⟨j, hj⟩ (mem_univ _)
    have hs := (χ ⟨j, hj⟩).map_target ht
    have h1 := (trans_analyticAt (hχ ⟨j, hj⟩) hχ' hs h).differentiableAt.hasDerivAt
    have h3 : χ ⟨j, hj⟩ (pt χ p.2 ⟨j, hj⟩) = p.2 ⟨j, hj⟩ := (χ ⟨j, hj⟩).right_inv ht
    have h4 := deriv_charts (hχ ⟨j, hj⟩) (holChart_chartAt (pt χ p.2 ⟨j, hj⟩)) hχ' hs (mem_chart_source ℂ _) h
    rw [h3] at h1 h4
    have h5 : HasFDerivAt (fun q : Tan ι {j // Z.free j} => q.2 ⟨j, hj⟩)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : {j // Z.free j} => ℂ) ⟨j, hj⟩).comp
          (ContinuousLinearMap.snd ℝ (ι → ℝ) ({j // Z.free j} → ℂ))) p :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : {j // Z.free j} => ℂ) ⟨j, hj⟩).comp
        (ContinuousLinearMap.snd ℝ (ι → ℝ) ({j // Z.free j} → ℂ))).hasFDerivAt
    have h6 := (HasFDerivAt.comp (g := fun z => χ' ((χ ⟨j, hj⟩).symm z)) p
      (h1.hasFDerivAt.restrictScalars ℝ) h5).fderiv
    have h7 : fderiv ℝ (pc Z χ χ' j) p v = v.2 ⟨j, hj⟩ *
        deriv (fun z => χ' ((χ ⟨j, hj⟩).symm z)) (p.2 ⟨j, hj⟩) := by
      rw [h0]
      exact congrArg (fun T : Tan ι {j // Z.free j} →L[ℝ] ℂ => T v) h6
    rw [h7, h4, ProductCycle.pinVel, dif_pos hj]
    change _ = _ * (deriv (fun z => chartAt ℂ (pt χ p.2 ⟨j, hj⟩) ((χ ⟨j, hj⟩).symm z))
      (χ ⟨j, hj⟩ (pt χ p.2 ⟨j, hj⟩)) * v.2 ⟨j, hj⟩)
    rw [h3]
    ring
  · have h0 : pc Z χ χ' j = fun q => χ' (Z.x j q.1) := by
      funext q; rw [pc, pins_fixed Z _ _ hj]
    rw [pins_fixed Z _ _ hj] at h
    have h6 := (HasFDerivAt.comp (g := fun t => χ' (Z.x j t)) p
      ((path_smooth j hχ' h).differentiableAt (by simp)).hasFDerivAt
      (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).fderiv
    have h7 : fderiv ℝ (pc Z χ χ' j) p v = fderiv ℝ (fun t => χ' (Z.x j t)) p.1 v.1 := by
      rw [h0]
      exact congrArg (fun T : Tan ι {j // Z.free j} →L[ℝ] ℂ => T v) h6
    rw [h7, ProductCycle.pinVel, dif_neg hj]
    rfl

omit hχ hχ' in
/-- The velocity in the charts at the points. -/
theorem pinVel_eq (hχ' : HolChart χ') (t : ι → ℝ) (y : {j // Z.free j} → R.X) (h : Z.pins t y j ∈ χ'.source)
    (v : Tan ι {j // Z.free j}) : Z.pinVel t y j χ' v =
      fderiv ℝ (pc Z (fun l => chartAt ℂ (y l)) χ' j) (t, fun l => chartAt ℂ (y l) (y l)) v := by
  have h1 : pt (fun l => chartAt ℂ (y l)) (fun l => chartAt ℂ (y l) (y l)) = y := pt_chartAt y
  rw [pc_fderiv (fun l => holChart_chartAt _) hχ' (mem_dm t y) (by dsimp only; rw [h1]; exact h)]
  dsimp only
  rw [h1, tanMap_self]

omit hχ hχ' in
/-- The velocities in two charts. -/
theorem pinVel_change {χ₁ χ₂ : OpenPartialHomeomorph R.X ℂ} (h₁ : HolChart χ₁) (h₂ : HolChart χ₂) (t : ι → ℝ)
    (y : {j // Z.free j} → R.X) (hy₁ : Z.pins t y j ∈ χ₁.source) (hy₂ : Z.pins t y j ∈ χ₂.source)
    (v : Tan ι {j // Z.free j}) : Z.pinVel t y j χ₂ v =
      deriv (fun z => χ₂ (χ₁.symm z)) (χ₁ (Z.pins t y j)) * Z.pinVel t y j χ₁ v := by
  set χ : {j // Z.free j} → OpenPartialHomeomorph R.X ℂ := fun l => chartAt ℂ (y l) with hχ
  have hχh : ∀ l, HolChart (χ l) := fun l => holChart_chartAt _
  set p : Tan ι {j // Z.free j} := (t, fun l => chartAt ℂ (y l) (y l)) with hp
  have hpm : p ∈ dm ι χ := mem_dm t y
  have hpt : pt χ p.2 = y := pt_chartAt y
  have k1 : Z.pins p.1 (pt χ p.2) j ∈ χ₁.source := by rw [hpt]; exact hy₁
  rw [pinVel_eq h₁ t y hy₁, pinVel_eq h₂ t y hy₂]
  have h3 : pc Z χ χ₂ j =ᶠ[𝓝 p] fun q => χ₂ (χ₁.symm (pc Z χ χ₁ j q)) := by
    filter_upwards [pins_ev hχh hpm k1] with q hq
    rw [pc, pc, χ₁.left_inv hq]
  have h4 : pc Z χ χ₁ j p = χ₁ (Z.pins t y j) := by rw [pc, hpt]
  have h5 := (trans_analyticAt h₁ h₂ hy₁ hy₂).differentiableAt.hasDerivAt
  rw [← h4] at h5 ⊢
  have h6 := (HasFDerivAt.comp (g := fun z => χ₂ (χ₁.symm z)) p (h5.hasFDerivAt.restrictScalars ℝ)
    ((pc_smooth hχh h₁ hpm k1).differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [h3.fderiv_eq]
  refine (congrArg (fun T : Tan ι {j // Z.free j} →L[ℝ] ℂ => T v) h6).trans ?_
  change fderiv ℝ (pc Z χ χ₁ j) p v * _ = _
  rw [mul_comm]

end Pins

section Tangent

/-- The tangent vectors of the cycle have the components `pinVel`. -/
theorem tangent_snd {R : RefSurface} {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (Z : ProductCycle R k ι)
    (t : ι → ℝ) (y : {j // Z.free j} → R.X) (l : ι ⊕ ({j // Z.free j} × Fin 2)) (j : Fin k) :
    (Z.tangent t y l).2 j = Z.pinVel t y j (chartAt ℂ (Z.pins t y j)) (tanBasis l) := by
  unfold ProductCycle.pinVel
  split_ifs with hj
  · have h1 : ∀ w : Tan ι {j // Z.free j},
        deriv (fun z => chartAt ℂ (Z.pins t y j) ((chartAt ℂ (y ⟨j, hj⟩)).symm z)) (chartAt ℂ (y ⟨j, hj⟩) (y ⟨j, hj⟩)) *
          w.2 ⟨j, hj⟩ = w.2 ⟨j, hj⟩ := fun w => by
      rw [pins_free Z t y hj]
      exact congrFun (congrArg Prod.snd (tanMap_self y w)) ⟨j, hj⟩
    rw [h1]
    rcases l with i | ⟨l, d⟩
    · change (if Z.free j then (0 : ℂ) else _) = 0
      rw [if_pos hj]
    · change (Pi.single l.1 (if d = 0 then (1 : ℂ) else I) : Fin k → ℂ) j =
        (Pi.single l (if d = 0 then (1 : ℂ) else I) : {j // Z.free j} → ℂ) ⟨j, hj⟩
      by_cases h : l = ⟨j, hj⟩
      · subst h; simp
      · rw [Pi.single_eq_of_ne (Ne.symm h), Pi.single_eq_of_ne fun h' => h (Subtype.ext h'.symm)]
  · rcases l with i | ⟨l, d⟩
    · change (if Z.free j then (0 : ℂ) else _) = _
      rw [if_neg hj, pins_fixed Z t y hj]
      rfl
    · change (Pi.single l.1 (if d = 0 then (1 : ℂ) else I) : Fin k → ℂ) j = fderiv ℝ _ t 0
      rw [map_zero, Pi.single_eq_of_ne fun h => hj (by rw [h]; exact l.2)]

theorem tangent_fst {R : RefSurface} {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (Z : ProductCycle R k ι)
    (t : ι → ℝ) (y : {j // Z.free j} → R.X) (l : ι ⊕ ({j // Z.free j} × Fin 2)) :
    (Z.tangent t y l).1 = fderiv ℝ Z.c t (tanBasis l : Tan ι {j // Z.free j}).1 := by
  rcases l with i | ⟨l, d⟩
  · rfl
  · change (0 : Fin R.g ⊕ Fin R.g → ℝ) = fderiv ℝ Z.c t 0
    rw [map_zero]

end Tangent

end CycleChern

namespace CycleChern

/-! ### A curvature plus a scalar -/

/-! ### Forms on the surface, pulled back by the pins -/

section Pull

theorem real_lin (T : ℂ →L[ℝ] ℂ) (u : ℂ) : T u = (u.re : ℂ) * T 1 + (u.im : ℂ) * T I := by
  have h3 : u = u.re • (1 : ℂ) + u.im • I := by simp [re_add_im]
  conv_lhs => rw [h3]
  rw [map_add, map_smul, map_smul, real_smul, real_smul]

theorem real_lin' (T : ℂ →L[ℝ] ℝ) (u : ℂ) : T u = u.re * T 1 + u.im * T I := by
  have h3 : u = u.re • (1 : ℂ) + u.im • I := by simp [re_add_im]
  conv_lhs => rw [h3]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

section Deriv

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f g : W → ℂ} {ρ : W → ℝ} {p : W}

theorem fd_conj_mul (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    HasFDerivAt (fun q => conj (f q) * g q) (conj (f p) • fderiv ℝ g p +
      g p • ((conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ f p))) p :=
  ((conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp p hf.hasFDerivAt).mul hg.hasFDerivAt

theorem fd_re (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (u : W) :
    fderiv ℝ (fun q => 2 * (conj (f q) * g q).re) p u =
      2 * ((conj (f p) * fderiv ℝ g p u).re + (conj (fderiv ℝ f p u) * g p).re) := by
  have h1 := ((reCLM.hasFDerivAt.comp p (fd_conj_mul hf hg)).const_mul 2).fderiv
  refine (congrArg (fun T : W →L[ℝ] ℝ => T u) h1).trans ?_
  change 2 * (conj (f p) * fderiv ℝ g p u + g p * conj (fderiv ℝ f p u)).re = _
  rw [add_re, mul_comm (g p)]

theorem fd_im (hρ : DifferentiableAt ℝ ρ p) (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (u : W) :
    fderiv ℝ (fun q => ρ q * (conj (f q) * g q).im) p u = fderiv ℝ ρ p u * (conj (f p) * g p).im +
      ρ p * ((conj (f p) * fderiv ℝ g p u).im + (conj (fderiv ℝ f p u) * g p).im) := by
  have h1 := (hρ.hasFDerivAt.mul (imCLM.hasFDerivAt.comp p (fd_conj_mul hf hg))).fderiv
  refine (congrArg (fun T : W →L[ℝ] ℝ => T u) h1).trans ?_
  change ρ p * (conj (f p) * fderiv ℝ g p u + g p * conj (fderiv ℝ f p u)).im +
    (conj (f p) * g p).im * fderiv ℝ ρ p u = _
  rw [add_im, mul_comm (g p)]
  ring

/-- The velocity `D X · v` of a smooth map, and its derivatives. -/
theorem fd_vel {X : W → ℂ} (hX : ContDiffAt ℝ ∞ X p) (v : W) :
    ContDiffAt ℝ ∞ (fun q => fderiv ℝ X q v) p ∧
      ∀ u, fderiv ℝ (fun q => fderiv ℝ X q v) p u = fderiv ℝ (fun q => fderiv ℝ X q u) p v := by
  have h0 : ContDiffAt ℝ ∞ (fderiv ℝ X) p := hX.fderiv_right (m := ∞) (by simp)
  have h1 : DifferentiableAt ℝ (fderiv ℝ X) p := h0.differentiableAt (by simp)
  have h2 : ∀ u v, fderiv ℝ (fun q => fderiv ℝ X q v) p u = fderiv ℝ (fderiv ℝ X) p u v := by
    intro u v
    rw [fderiv_clm_apply h1 (differentiableAt_const v)]
    simp
  refine ⟨h0.clm_apply contDiffAt_const, fun u => ?_⟩
  rw [h2, h2]
  exact (hX.isSymmSndFDerivAt (by simp)) u v

end Deriv

theorem fderiv_shift {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : V → E} {e : V} {c : E} (h : ∀ x, f (x + e) = f x + c) (x : V) :
    fderiv ℝ f (x + e) = fderiv ℝ f x := by
  have h1 : (fun x => f (x + e)) = fun x => f x + c := funext h
  have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := x) e
  rw [← h2, h1, fderiv_add_const]

/-- The value of a one-form in two charts. -/
theorem formAt_change {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] (e : closedForms X)
    {c c' : OpenPartialHomeomorph X ℂ} (hc : HolChart c) (hc' : HolChart c') {x : X} (hx : x ∈ c.source)
    (hx' : x ∈ c'.source) (ξ : ℂ) :
    formAt e c x ξ = formAt e c' x (deriv (fun z => c' (c.symm z)) (c x) * ξ) := by
  rw [formAt, formAt, e.2.2.1 c c' hc hc' x ⟨hx, hx'⟩, map_mul, conj_conj, mul_assoc]

variable {R : RefSurface} {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (Z : ProductCycle R k ι)

/-- The velocity of a pin as a linear map. -/
def pv (t : ι → ℝ) (y : {j // Z.free j} → R.X) (j : Fin k) (χ : OpenPartialHomeomorph R.X ℂ) :
    Tan ι {j // Z.free j} →L[ℝ] ℂ :=
  if hj : Z.free j then (ContinuousLinearMap.mul ℝ ℂ (deriv (fun z => χ ((chartAt ℂ (y ⟨j, hj⟩)).symm z))
    (chartAt ℂ (y ⟨j, hj⟩) (y ⟨j, hj⟩)))).comp ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : {j // Z.free j} => ℂ) ⟨j, hj⟩).comp (ContinuousLinearMap.snd ℝ (ι → ℝ) ({j // Z.free j} → ℂ)))
  else (fderiv ℝ (fun t' => χ (Z.x j t')) t).comp (ContinuousLinearMap.fst ℝ (ι → ℝ) ({j // Z.free j} → ℂ))

theorem pv_apply (t : ι → ℝ) (y : {j // Z.free j} → R.X) (j : Fin k) (χ : OpenPartialHomeomorph R.X ℂ)
    (v : Tan ι {j // Z.free j}) : pv Z t y j χ v = Z.pinVel t y j χ v := by
  unfold pv ProductCycle.pinVel
  split_ifs with hj <;> rfl

theorem pv_per (i : ι) (t : ι → ℝ) (y : {j // Z.free j} → R.X) (j : Fin k) (χ : OpenPartialHomeomorph R.X ℂ) :
    pv Z (t + Pi.single i 1) y j χ = pv Z t y j χ := by
  unfold pv
  split_ifs with hj
  · rfl
  · rw [fderiv_shift (c := 0) (fun t => by rw [Z.x_per, add_zero]) t]

/-- The pullback of a closed one-form by the pin `j`. -/
def pull1 (e : closedForms R.X) (j : Fin k) : Form1 R ι {j // Z.free j} := fun t y =>
  (2 : ℝ) • (reCLM.comp ((ContinuousLinearMap.mul ℝ ℂ (conj (e.1 (chartAt ℂ (Z.pins t y j))
    (chartAt ℂ (Z.pins t y j) (Z.pins t y j))))).comp (pv Z t y j (chartAt ℂ (Z.pins t y j)))))

theorem pull1_apply (e : closedForms R.X) (j : Fin k) (t : ι → ℝ) (y : {j // Z.free j} → R.X)
    (v : Tan ι {j // Z.free j}) : pull1 Z e j t y v = formAt e (chartAt ℂ (Z.pins t y j)) (Z.pins t y j)
      (Z.pinVel t y j (chartAt ℂ (Z.pins t y j)) v) := by
  rw [← pv_apply]; rfl

theorem pull1_chart (e : closedForms R.X) (j : Fin k) (t : ι → ℝ) (y : {j // Z.free j} → R.X)
    (v : Tan ι {j // Z.free j}) {χ' : OpenPartialHomeomorph R.X ℂ} (hχ' : HolChart χ') (h : Z.pins t y j ∈ χ'.source) :
    pull1 Z e j t y v = formAt e χ' (Z.pins t y j) (Z.pinVel t y j χ' v) := by
  rw [pull1_apply, formAt_change e (holChart_chartAt _) hχ' (mem_chart_source ℂ _) h,
    pinVel_change (holChart_chartAt _) hχ' t y (mem_chart_source ℂ _) h]

/-- The bilinear form `(a, b) ↦ Im (conj a · b)`. -/
def imB : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ imCLM).comp ((ContinuousLinearMap.mul ℝ ℂ).comp (conjCLE : ℂ →L[ℝ] ℂ))

theorem imB_apply (a b : ℂ) : imB a b = (conj a * b).im := rfl

/-- The pullback of the area form by the pin `j`. -/
def pull2 (j : Fin k) : Form2 R ι {j // Z.free j} := fun t y =>
  R.h.dens (chartAt ℂ (Z.pins t y j)) (chartAt ℂ (Z.pins t y j) (Z.pins t y j)) •
    imB.bilinearComp (pv Z t y j (chartAt ℂ (Z.pins t y j))) (pv Z t y j (chartAt ℂ (Z.pins t y j)))

theorem pull2_apply (j : Fin k) (t : ι → ℝ) (y : {j // Z.free j} → R.X) (u v : Tan ι {j // Z.free j}) :
    pull2 Z j t y u v = R.h.dens (chartAt ℂ (Z.pins t y j)) (chartAt ℂ (Z.pins t y j) (Z.pins t y j)) *
      (conj (Z.pinVel t y j (chartAt ℂ (Z.pins t y j)) u) * Z.pinVel t y j (chartAt ℂ (Z.pins t y j)) v).im := by
  rw [← pv_apply, ← pv_apply]; rfl

theorem pull2_chart (j : Fin k) (t : ι → ℝ) (y : {j // Z.free j} → R.X) (u v : Tan ι {j // Z.free j})
    {χ' : OpenPartialHomeomorph R.X ℂ} (hχ' : HolChart χ') (h : Z.pins t y j ∈ χ'.source) :
    pull2 Z j t y u v = R.h.dens χ' (χ' (Z.pins t y j)) *
      (conj (Z.pinVel t y j χ' u) * Z.pinVel t y j χ' v).im := by
  rw [pull2_apply, R.h.change (chartAt ℂ (Z.pins t y j)) χ' (holChart_chartAt _) hχ' _ ⟨mem_chart_source ℂ _, h⟩,
    pinVel_change (holChart_chartAt _) hχ' t y (mem_chart_source ℂ _) h u,
    pinVel_change (holChart_chartAt _) hχ' t y (mem_chart_source ℂ _) h v]
  set d := deriv (fun z => χ' ((chartAt ℂ (Z.pins t y j)).symm z)) (chartAt ℂ (Z.pins t y j) (Z.pins t y j))
  have h1 : ∀ a b : ℂ, conj (d * a) * (d * b) = ((‖d‖ ^ 2 : ℝ) : ℂ) * (conj a * b) := fun a b => by
    rw [map_mul, ofReal_pow, ← conj_mul']
    ring
  rw [h1, im_ofReal_mul]
  ring

/-- The pullback of a function by the pin `j`. -/
def pull0 (f : R.X → ℝ) (j : Fin k) : Fun0 R ι {j // Z.free j} := fun t y => f (Z.pins t y j)

section Local

variable {Z} {χ : {j // Z.free j} → OpenPartialHomeomorph R.X ℂ} (hχ : ∀ j, HolChart (χ j))
  {p : Tan ι {j // Z.free j}} (hp : p ∈ dm ι χ) {j : Fin k}
include hχ hp

theorem pull1_near (e : closedForms R.X) {χ' : OpenPartialHomeomorph R.X ℂ} (hχ' : HolChart χ')
    (h : Z.pins p.1 (pt χ p.2) j ∈ χ'.source) (v : Tan ι {j // Z.free j}) :
    w1 (pull1 Z e j) χ v =ᶠ[𝓝 p] fun q => 2 * (conj (e.1 χ' (pc Z χ χ' j q)) * fderiv ℝ (pc Z χ χ' j) q v).re := by
  filter_upwards [(dm_open χ).mem_nhds hp, pins_ev hχ hp h] with q hq hq'
  rw [w1, pull1_chart Z e j _ _ _ hχ' hq', pc_fderiv hχ hχ' hq hq']
  rfl

theorem pull2_near {χ' : OpenPartialHomeomorph R.X ℂ} (hχ' : HolChart χ')
    (h : Z.pins p.1 (pt χ p.2) j ∈ χ'.source) (u v : Tan ι {j // Z.free j}) :
    w2 (pull2 Z j) χ u v =ᶠ[𝓝 p] fun q => R.h.dens χ' (pc Z χ χ' j q) *
      (conj (fderiv ℝ (pc Z χ χ' j) q u) * fderiv ℝ (pc Z χ χ' j) q v).im := by
  filter_upwards [(dm_open χ).mem_nhds hp, pins_ev hχ hp h] with q hq hq'
  rw [w2, pull2_chart Z j _ _ _ _ hχ' hq', pc_fderiv hχ hχ' hq hq', pc_fderiv hχ hχ' hq hq']
  rfl

theorem pull0_near (f : R.X → ℝ) {χ' : OpenPartialHomeomorph R.X ℂ}
    (h : Z.pins p.1 (pt χ p.2) j ∈ χ'.source) :
    w0 (pull0 Z f j) χ =ᶠ[𝓝 p] fun q => f (χ'.symm (pc Z χ χ' j q)) := by
  filter_upwards [pins_ev hχ hp h] with q hq'
  rw [w0, pull0, pc, χ'.left_inv hq']

end Local

theorem Cl.pull1 (e : closedForms R.X) (j : Fin k) : Cl (pull1 Z e j) where
  per i t y := by
    unfold CycleChern.pull1
    rw [pins_per, pv_per]
  smooth χ hχ v p hp := by
    have hχ' := holChart_chartAt (Z.pins p.1 (pt χ p.2) j)
    have h := mem_chart_source ℂ (Z.pins p.1 (pt χ p.2) j)
    refine ContDiffAt.contDiffWithinAt (ContDiffAt.congr_of_eventuallyEq ?_ (pull1_near hχ hp e hχ' h v))
    have hX := pc_smooth hχ hχ' hp h
    have hc : ContDiffAt ℝ ∞ (fun q => e.1 (chartAt ℂ (Z.pins p.1 (pt χ p.2) j))
        (pc Z χ (chartAt ℂ (Z.pins p.1 (pt χ p.2) j)) j q)) p :=
      ContDiffAt.comp (g := e.1 (chartAt ℂ (Z.pins p.1 (pt χ p.2) j))) p
        ((e.2.1 _ hχ').contDiffAt ((chartAt ℂ _).open_target.mem_nhds ((chartAt ℂ _).map_source h))) hX
    have h1 := ((conjCLE : ℂ →L[ℝ] ℂ).contDiff.contDiffAt.comp p hc).mul (fd_vel hX v).1
    exact contDiffAt_const.mul (reCLM.contDiff.contDiffAt.comp p h1)
  closed χ hχ p hp u v := by
    have hχ' := holChart_chartAt (Z.pins p.1 (pt χ p.2) j)
    have h := mem_chart_source ℂ (Z.pins p.1 (pt χ p.2) j)
    rw [(pull1_near hχ hp e hχ' h v).fderiv_eq, (pull1_near hχ hp e hχ' h u).fderiv_eq]
    set c := chartAt ℂ (Z.pins p.1 (pt χ p.2) j) with hc
    have hX := pc_smooth hχ hχ' hp h
    have hz : pc Z χ c j p ∈ c.target := c.map_source h
    have hd : DifferentiableAt ℝ (e.1 c) (pc Z χ c j p) :=
      ((e.2.1 c hχ').contDiffAt (c.open_target.mem_nhds hz)).differentiableAt (by simp)
    have hX' : DifferentiableAt ℝ (pc Z χ c j) p := hX.differentiableAt (by simp)
    have hcd : DifferentiableAt ℝ (fun q => e.1 c (pc Z χ c j q)) p := DifferentiableAt.comp p hd hX'
    have hcf : ∀ w, fderiv ℝ (fun q => e.1 c (pc Z χ c j q)) p w =
        fderiv ℝ (e.1 c) (pc Z χ c j p) (fderiv ℝ (pc Z χ c j) p w) := fun w =>
      congrArg (fun T : Tan ι {j // Z.free j} →L[ℝ] ℂ => T w) (hd.hasFDerivAt.comp p hX'.hasFDerivAt).fderiv
    have hv := fun v => (fd_vel hX v).1.differentiableAt (n := ∞) (by simp)
    rw [fd_re hcd (hv v), fd_re hcd (hv u), hcf, hcf, (fd_vel hX v).2 u]
    have h0 := e.2.2.2 c hχ' _ hz
    set T := fderiv ℝ (e.1 c) (pc Z χ c j p)
    have h2 : (T 1).im = (T I).re := by
      simp only [dC, mul_im, sub_im, sub_re, I_re, I_im] at h0
      norm_num at h0
      linarith
    rw [real_lin T (fderiv ℝ (pc Z χ c j) p u), real_lin T (fderiv ℝ (pc Z χ c j) p v)]
    simp only [mul_re, conj_re, conj_im, add_re, add_im, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]
    linear_combination 2 * ((fderiv ℝ (pc Z χ c j) p u).re * (fderiv ℝ (pc Z χ c j) p v).im -
      (fderiv ℝ (pc Z χ c j) p u).im * (fderiv ℝ (pc Z χ c j) p v).re) * h2

theorem Cl2.pull2 (j : Fin k) : Cl2 (pull2 Z j) where
  per i t y := by
    unfold CycleChern.pull2
    rw [pins_per, pv_per]
  anti t y u v := by
    rw [pull2_apply, pull2_apply]
    simp only [mul_im, conj_re, conj_im]
    ring
  smooth χ hχ u v p hp := by
    have hχ' := holChart_chartAt (Z.pins p.1 (pt χ p.2) j)
    have h := mem_chart_source ℂ (Z.pins p.1 (pt χ p.2) j)
    refine ContDiffAt.contDiffWithinAt (ContDiffAt.congr_of_eventuallyEq ?_ (pull2_near hχ hp hχ' h u v))
    have hX := pc_smooth hχ hχ' hp h
    have hc : ContDiffAt ℝ ∞ (fun q => R.h.dens (chartAt ℂ (Z.pins p.1 (pt χ p.2) j))
        (pc Z χ (chartAt ℂ (Z.pins p.1 (pt χ p.2) j)) j q)) p :=
      ContDiffAt.comp (g := R.h.dens (chartAt ℂ (Z.pins p.1 (pt χ p.2) j))) p
        (R.h.contDiffAt hχ' ((chartAt ℂ _).map_source h)) hX
    have h1 := ((conjCLE : ℂ →L[ℝ] ℂ).contDiff.contDiffAt.comp p (fd_vel hX u).1).mul (fd_vel hX v).1
    exact hc.mul (imCLM.contDiff.contDiffAt.comp p h1)
  closed χ hχ p hp u v w := by
    have hχ' := holChart_chartAt (Z.pins p.1 (pt χ p.2) j)
    have h := mem_chart_source ℂ (Z.pins p.1 (pt χ p.2) j)
    rw [(pull2_near hχ hp hχ' h v w).fderiv_eq, (pull2_near hχ hp hχ' h w u).fderiv_eq,
      (pull2_near hχ hp hχ' h u v).fderiv_eq]
    set c := chartAt ℂ (Z.pins p.1 (pt χ p.2) j) with hc
    have hX := pc_smooth hχ hχ' hp h
    have hz : pc Z χ c j p ∈ c.target := c.map_source h
    have hd : DifferentiableAt ℝ (R.h.dens c) (pc Z χ c j p) :=
      (R.h.contDiffAt hχ' hz).differentiableAt (by simp)
    have hX' : DifferentiableAt ℝ (pc Z χ c j) p := hX.differentiableAt (by simp)
    have hcd : DifferentiableAt ℝ (fun q => R.h.dens c (pc Z χ c j q)) p := DifferentiableAt.comp p hd hX'
    have hcf : ∀ w, fderiv ℝ (fun q => R.h.dens c (pc Z χ c j q)) p w =
        fderiv ℝ (R.h.dens c) (pc Z χ c j p) (fderiv ℝ (pc Z χ c j) p w) := fun w =>
      congrArg (fun T : Tan ι {j // Z.free j} →L[ℝ] ℝ => T w) (hd.hasFDerivAt.comp p hX'.hasFDerivAt).fderiv
    have hv := fun v => (fd_vel hX v).1.differentiableAt (n := ∞) (by simp)
    rw [fd_im hcd (hv v) (hv w), fd_im hcd (hv w) (hv u), fd_im hcd (hv u) (hv v), hcf, hcf, hcf,
      (fd_vel hX v).2 u, (fd_vel hX w).2 u, (fd_vel hX w).2 v]
    set T := fderiv ℝ (R.h.dens c) (pc Z χ c j p)
    rw [real_lin' T (fderiv ℝ (pc Z χ c j) p u), real_lin' T (fderiv ℝ (pc Z χ c j) p v),
      real_lin' T (fderiv ℝ (pc Z χ c j) p w)]
    simp only [mul_im, conj_re, conj_im]
    ring

theorem Sm.pull0 {f : R.X → ℝ} (hf : SmoothFun f) (j : Fin k) : Sm (pull0 Z f j) := by
  intro χ hχ p hp
  have hχ' := holChart_chartAt (Z.pins p.1 (pt χ p.2) j)
  have h := mem_chart_source ℂ (Z.pins p.1 (pt χ p.2) j)
  refine ContDiffAt.contDiffWithinAt (ContDiffAt.congr_of_eventuallyEq ?_ (pull0_near hχ hp f h))
  exact ContDiffAt.comp (g := fun z => f ((chartAt ℂ (Z.pins p.1 (pt χ p.2) j)).symm z)) p
    (hf.contDiffAt hχ' ((chartAt ℂ _).map_source h)) (pc_smooth hχ hχ' hp h)

theorem pull0_per (f : R.X → ℝ) (j : Fin k) (i : ι) (t : ι → ℝ) (y : {j // Z.free j} → R.X) :
    pull0 Z f j (t + Pi.single i 1) y = pull0 Z f j t y := by
  rw [pull0, pull0, pins_per]

/-- The differential of a function of a pin. -/
theorem dU_pull0 {f : R.X → ℝ} (hf : SmoothFun f) (j : Fin k) (t : ι → ℝ) (y : {j // Z.free j} → R.X)
    (v : Tan ι {j // Z.free j}) {χ' : OpenPartialHomeomorph R.X ℂ} (hχ' : HolChart χ')
    (h : Z.pins t y j ∈ χ'.source) :
    dU (pull0 Z f j) t y v =
      fderiv ℝ (fun z => f (χ'.symm z)) (χ' (Z.pins t y j)) (Z.pinVel t y j χ' v) := by
  set χ : {j // Z.free j} → OpenPartialHomeomorph R.X ℂ := fun l => chartAt ℂ (y l) with hχ
  have hχh : ∀ l, HolChart (χ l) := fun l => holChart_chartAt _
  set p : Tan ι {j // Z.free j} := (t, fun l => chartAt ℂ (y l) (y l)) with hp
  have hpm : p ∈ dm ι χ := mem_dm t y
  have hpt : pt χ p.2 = y := pt_chartAt y
  have k1 : Z.pins p.1 (pt χ p.2) j ∈ χ'.source := by rw [hpt]; exact h
  have h4 : pc Z χ χ' j p = χ' (Z.pins t y j) := by rw [pc, hpt]
  change fderiv ℝ (w0 (pull0 Z f j) χ) p v = _
  rw [(pull0_near hχh hpm f k1).fderiv_eq, pinVel_eq hχ' t y h, ← h4]
  have hd : DifferentiableAt ℝ (fun z => f (χ'.symm z)) (pc Z χ χ' j p) := by
    rw [h4]
    exact (hf.contDiffAt hχ' (χ'.map_source h)).differentiableAt (by simp)
  exact congrArg (fun T : Tan ι {j // Z.free j} →L[ℝ] ℝ => T v)
    (hd.hasFDerivAt.comp p ((pc_smooth hχh hχ' hpm k1).differentiableAt (by simp)).hasFDerivAt).fderiv

/-- The flux as a function of the parameters. -/
def flx (l : Fin R.g ⊕ Fin R.g) : Fun0 R ι {j // Z.free j} := fun t _ => Z.c t l

theorem Sm.flx (l : Fin R.g ⊕ Fin R.g) : Sm (flx Z l) := fun χ _ => by
  have h : ContDiff ℝ ∞ fun p : Tan ι {j // Z.free j} => Z.c p.1 l :=
    (contDiff_pi.1 Z.c_smooth l).comp contDiff_fst
  exact h.contDiffOn

theorem Cl.flx (l : Fin R.g ⊕ Fin R.g) : Cl (CycleChern.dU (CycleChern.flx Z l)) :=
  Cl.dU (Sm.flx Z l) fun i => by
    obtain ⟨n, hn⟩ := Z.c_per i l
    exact ⟨n, fun t _ => hn t⟩

theorem dU_flx (l : Fin R.g ⊕ Fin R.g) (t : ι → ℝ) (y : {j // Z.free j} → R.X) (v : Tan ι {j // Z.free j}) :
    dU (flx Z l) t y v = fderiv ℝ Z.c t v.1 l := by
  have h1 : HasFDerivAt Z.c (fderiv ℝ Z.c t) t := (Z.c_smooth.differentiable (by simp) t).hasFDerivAt
  have h2 := h1.comp (t, fun l => chartAt ℂ (y l) (y l))
    (hasFDerivAt_fst (𝕜 := ℝ) (p := ((t, fun l => chartAt ℂ (y l) (y l)) : Tan ι {j // Z.free j})))
  have h3 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin R.g ⊕ Fin R.g => ℝ) l).hasFDerivAt.comp _ h2).fderiv
  exact congrArg (fun T : Tan ι {j // Z.free j} →L[ℝ] ℝ => T v) h3

theorem Cl.pull0 {f : R.X → ℝ} (hf : SmoothFun f) (j : Fin k) : Cl (CycleChern.dU (CycleChern.pull0 Z f j)) :=
  Cl.dU (Sm.pull0 Z hf j) fun i => ⟨0, fun t y => by rw [pull0_per, add_zero]⟩

end Pull

end CycleChern

namespace CycleChern

/-! ### A curvature plus a scalar -/

/-! ### The state form and the model form -/

section State

section Sums

variable {R : RefSurface} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {A : Type*}

theorem sum1 (s : Finset A) (α : A → Form1 R ι κ) (t : ι → ℝ) (y : κ → R.X) (v : Tan ι κ) :
    (∑ a ∈ s, α a) t y v = ∑ a ∈ s, α a t y v := by
  rw [Finset.sum_apply, Finset.sum_apply, _root_.sum_apply]

theorem sum2 (s : Finset A) (Ω : A → Form2 R ι κ) (t : ι → ℝ) (y : κ → R.X) (u v : Tan ι κ) :
    (∑ a ∈ s, Ω a) t y u v = ∑ a ∈ s, Ω a t y u v := by
  rw [Finset.sum_apply, Finset.sum_apply, _root_.sum_apply, _root_.sum_apply]

theorem add1 (α β : Form1 R ι κ) (t : ι → ℝ) (y : κ → R.X) (v : Tan ι κ) : (α + β) t y v = α t y v + β t y v := rfl

theorem add2 (α β : Form2 R ι κ) (t : ι → ℝ) (y : κ → R.X) (u v : Tan ι κ) :
    (α + β) t y u v = α t y u v + β t y u v := rfl

theorem smul1 (c : ℝ) (α : Form1 R ι κ) (t : ι → ℝ) (y : κ → R.X) (v : Tan ι κ) : (c • α) t y v = c * α t y v := rfl

theorem smul2 (c : ℝ) (α : Form2 R ι κ) (t : ι → ℝ) (y : κ → R.X) (u v : Tan ι κ) :
    (c • α) t y u v = c * α t y u v := rfl

end Sums

variable {R : RefSurface} {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (Z : ProductCycle R k ι)

/-- The components of `abelMap`, as closed one-forms on the cycle. -/
def ab : Fin R.g ⊕ Fin R.g → Form1 R ι {j // Z.free j}
  | .inl i => dU (flx Z (.inl i)) + (-1 : ℝ) • ∑ j, pull1 Z (R.basis.e (.inr i)) j
  | .inr i => dU (flx Z (.inr i)) + ∑ j, pull1 Z (R.basis.e (.inl i)) j

theorem Cl.ab : ∀ l, Cl (ab Z l)
  | .inl i => (Cl.flx Z _).add ((Cl.sum _ fun j _ => Cl.pull1 Z _ j).smul _)
  | .inr i => (Cl.flx Z _).add (Cl.sum _ fun j _ => Cl.pull1 Z _ j)

theorem ab_inl (i : Fin R.g) (t : ι → ℝ) (y : {j // Z.free j} → R.X) (v : Tan ι {j // Z.free j}) :
    ab Z (.inl i) t y v = fderiv ℝ Z.c t v.1 (.inl i) - ∑ j, pull1 Z (R.basis.e (.inr i)) j t y v := by
  rw [ab, add1, smul1, sum1, dU_flx]; ring

theorem ab_inr (i : Fin R.g) (t : ι → ℝ) (y : {j // Z.free j} → R.X) (v : Tan ι {j // Z.free j}) :
    ab Z (.inr i) t y v = fderiv ℝ Z.c t v.1 (.inr i) + ∑ j, pull1 Z (R.basis.e (.inl i)) j t y v := by
  rw [ab, add1, sum1, dU_flx]

theorem abelMap_tangent (t : ι → ℝ) (y : {j // Z.free j} → R.X) (b : ι ⊕ ({j // Z.free j} × Fin 2)) :
    abelMap R (fun j => chartAt ℂ (Z.pins t y j)) (Z.pins t y) (Z.tangent t y b) =
      fun l => ab Z l t y (tanBasis b) := by
  funext l
  rcases l with i | i
  · rw [ab_inl, abelMap, tangent_fst]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [pull1_apply, tangent_snd]
  · rw [ab_inr, abelMap, tangent_fst]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [pull1_apply, tangent_snd]

/-- The form `stateForm` on the cycle. -/
def sF (N : ℕ) : Form2 R ι {j // Z.free j} :=
  (-(N / (2 * Real.pi)) : ℝ) • ∑ j, pull2 Z j + (-(1 / 3) : ℝ) • ∑ i, wd (ab Z (.inl i)) (ab Z (.inr i))

theorem Cl2.sF (N : ℕ) : Cl2 (sF Z N) :=
  ((Cl2.sum _ fun j _ => Cl2.pull2 Z j).smul _).add ((Cl2.sum _ fun i _ => Cl2.wd (Cl.ab Z _) (Cl.ab Z _)).smul _)

theorem sF_tangent (N : ℕ) (t : ι → ℝ) (y : {j // Z.free j} → R.X) (a b : ι ⊕ ({j // Z.free j} × Fin 2)) :
    sF Z N t y (tanBasis a) (tanBasis b) =
      stateForm R N (fun j => chartAt ℂ (Z.pins t y j)) (Z.pins t y) (Z.tangent t y a) (Z.tangent t y b) := by
  rw [stateForm, abelMap_tangent, abelMap_tangent, sF, add2, smul2, smul2, sum2, sum2, symp]
  have h1 : ∀ j, pull2 Z j t y (tanBasis a) (tanBasis b) =
      R.h.dens (chartAt ℂ (Z.pins t y j)) (chartAt ℂ (Z.pins t y j) (Z.pins t y j)) *
        (conj ((Z.tangent t y a).2 j) * (Z.tangent t y b).2 j).im := fun j => by
    rw [pull2_apply, tangent_snd, tangent_snd]
  have h2 : ∀ i, wd (ab Z (.inl i)) (ab Z (.inr i)) t y (tanBasis a) (tanBasis b) =
      ab Z (.inl i) t y (tanBasis a) * ab Z (.inr i) t y (tanBasis b) -
        ab Z (.inr i) t y (tanBasis a) * ab Z (.inl i) t y (tanBasis b) := fun i => wd_apply _ _ _ _ _ _
  simp only [h1, h2, ← Finset.sum_div]
  ring

/-! #### The model form -/

theorem Sm.sum {R : RefSurface} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {A : Type*}
    (s : Finset A) {U : A → Fun0 R ι κ} (h : ∀ a ∈ s, Sm (U a)) : Sm (∑ a ∈ s, U a) := by
  intro χ hχ
  have h1 : w0 (∑ a ∈ s, U a) χ = fun p => ∑ a ∈ s, w0 (U a) χ p := by
    funext p; rw [w0, Finset.sum_apply, Finset.sum_apply]; rfl
  rw [h1]
  exact ContDiffOn.sum fun a ha => h a ha χ hχ

theorem dU_sum {R : RefSurface} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {A : Type*}
    (s : Finset A) {U : A → Fun0 R ι κ} (h : ∀ a ∈ s, Sm (U a)) (t : ι → ℝ) (y : κ → R.X) (v : Tan ι κ) :
    dU (∑ a ∈ s, U a) t y v = ∑ a ∈ s, dU (U a) t y v := by
  have h1 : (w0 (∑ a ∈ s, U a) fun j => chartAt ℂ (y j)) =
      fun p : Tan ι κ => ∑ a ∈ s, w0 (U a) (fun j => chartAt ℂ (y j)) p := by
    funext p; rw [w0, Finset.sum_apply, Finset.sum_apply]; rfl
  rw [dU, h1, fderiv_fun_sum fun a ha => diffAt (h a ha _ fun j => holChart_chartAt _) (mem_dm t y),
    _root_.sum_apply]
  rfl

variable (f : Fin R.g ⊕ Fin R.g → R.X → ℝ)

/-- The sum of the values of `f l` at the pins. -/
def gF (l : Fin R.g ⊕ Fin R.g) : Fun0 R ι {j // Z.free j} := ∑ j, pull0 Z (f l) j

/-- The derivative of the flux of the reduced line, as closed one-forms on the cycle. -/
def rv (l : Fin R.g ⊕ Fin R.g) : Form1 R ι {j // Z.free j} := ab Z l + (-1 : ℝ) • dU (gF Z f l)

variable {f} (hf : ∀ l, SmoothFun (f l))
include hf

theorem Sm.gF (l : Fin R.g ⊕ Fin R.g) : Sm (gF Z f l) := Sm.sum _ fun j _ => Sm.pull0 Z (hf l) j

omit hf in
theorem gF_per (l : Fin R.g ⊕ Fin R.g) (i : ι) (t : ι → ℝ) (y : {j // Z.free j} → R.X) :
    gF Z f l (t + Pi.single i 1) y = gF Z f l t y := by
  simp only [gF, Finset.sum_apply, pull0_per]

theorem Cl.gF (l : Fin R.g ⊕ Fin R.g) : Cl (CycleChern.dU (CycleChern.gF Z f l)) :=
  Cl.dU (Sm.gF Z hf l) fun i => ⟨0, fun t y => by rw [gF_per, add_zero]⟩

theorem Cl.rv (l : Fin R.g ⊕ Fin R.g) : Cl (CycleChern.rv Z f l) := (Cl.ab Z l).add ((Cl.gF Z hf l).smul _)

variable {n : ℕ} {fc hc : Fin n → R.X → ℝ} (hfc : ∀ i, SmoothFun (fc i)) (hhc : ∀ i, SmoothFun (hc i)) (N : ℕ)

omit hf in
variable (fc hc) in
/-- The exact part of the curvature of the lines of the pins. -/
def eF : Form2 R ι {j // Z.free j} := ∑ j, ∑ i, wd (dU (pull0 Z (fc i) j)) (dU (pull0 Z (hc i) j))

omit hf in
variable (fc hc) in
/-- The curvature of the lines of the pins. -/
def mu : Form2 R ι {j // Z.free j} := (-(N / (2 * Real.pi)) : ℝ) • ∑ j, pull2 Z j + (N : ℝ) • eF Z fc hc

omit hf in
include hfc hhc in
theorem Cl2.mu : Cl2 (mu Z fc hc N) :=
  ((Cl2.sum _ fun j _ => Cl2.pull2 Z j).smul _).add ((Cl2.sum _ fun j _ => Cl2.sum _ fun i _ =>
    Cl2.wd (Cl.pull0 Z (hfc i) j) (Cl.pull0 Z (hhc i) j)).smul _)

omit hf in
variable (f fc hc) in
/-- The form of the model connection, divided by the rank. -/
def mF : Form2 R ι {j // Z.free j} := (-(1 / 3) : ℝ) • ∑ i, wd (rv Z f (.inl i)) (rv Z f (.inr i)) + mu Z fc hc N

omit hf in
theorem mF_apply (t : ι → ℝ) (y : {j // Z.free j} → R.X) (u v : Tan ι {j // Z.free j}) :
    mF Z f fc hc N t y u v = -(1 / 3) * symp (fun l => rv Z f l t y u) (fun l => rv Z f l t y v) +
      mu Z fc hc N t y u v := by
  rw [mF, add2, smul2, sum2]
  rfl

include hfc hhc in
/-- The model form and the state form differ by an exact form. -/
theorem exists_exact : ∃ l, Ex (mF Z f fc hc N - sF Z N) l := by
  have h1 := Ex.sum Finset.univ fun i _ => (((Ex.mul (Sm.gF Z hf (.inl i)) (gF_per Z _) (Cl.ab Z (.inr i))).smul (-1)).add
    (Ex.mul (Sm.gF Z hf (.inr i)) (gF_per Z _) (Cl.ab Z (.inl i)))).add
      (Ex.mul (Sm.gF Z hf (.inl i)) (gF_per Z _) (Cl.gF Z hf (.inr i)))
  have h2 := Ex.sum Finset.univ fun j _ => Ex.sum Finset.univ fun i _ =>
    Ex.mul (Sm.pull0 Z (hfc i) j) (pull0_per Z _ j) (Cl.pull0 Z (hhc i) j)
  have h3 := (h1.smul (-(1 / 3))).add (h2.smul (N : ℝ))
  suffices h : mF Z f fc hc N - sF Z N = (-(1 / 3) : ℝ) • ∑ i, ((-1 : ℝ) • wd (dU (gF Z f (.inl i))) (ab Z (.inr i)) +
      wd (dU (gF Z f (.inr i))) (ab Z (.inl i)) + wd (dU (gF Z f (.inl i))) (dU (gF Z f (.inr i)))) +
      (N : ℝ) • ∑ j, ∑ i, wd (dU (pull0 Z (fc i) j)) (dU (pull0 Z (hc i) j)) from ⟨_, by rw [h]; exact h3⟩
  funext t y
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  change mF Z f fc hc N t y u v - sF Z N t y u v = _
  rw [mF, sF, mu, add2, add2, add2, add2, smul2, smul2, smul2, smul2, smul2, smul2, sum2, sum2, sum2, sum2, eF]
  have h4 : ∀ i, wd (rv Z f (.inl i)) (rv Z f (.inr i)) t y u v = wd (ab Z (.inl i)) (ab Z (.inr i)) t y u v +
      ((-1 : ℝ) • wd (dU (gF Z f (.inl i))) (ab Z (.inr i)) + wd (dU (gF Z f (.inr i))) (ab Z (.inl i)) +
        wd (dU (gF Z f (.inl i))) (dU (gF Z f (.inr i)))) t y u v := fun i => by
    rw [add2, add2, smul2]
    simp only [wd_apply, rv, add1, smul1]
    ring
  simp only [h4, Finset.sum_add_distrib]
  ring

variable {o : R.X} {r : R.X → ℝ} (p : Fin k → PointFamily R o r) {t : ι → ℝ} {y : {j // Z.free j} → R.X}
  (hp : ∀ j, Z.pins t y j ∈ (p j).χ.source)

include hp in
theorem redVel_eq (hab : ∀ (p : PointFamily R o r) (ζ : ℂ), ζ ∈ p.χ.target → ∀ (ξ : ℂ) (i : Fin R.g),
        fderiv ℝ p.β ζ ξ (.inl i) = formAt (R.basis.e (.inr i)) p.χ (p.χ.symm ζ) ξ +
          fderiv ℝ (fun z => f (.inl i) (p.χ.symm z)) ζ ξ ∧
        fderiv ℝ p.β ζ ξ (.inr i) = -formAt (R.basis.e (.inl i)) p.χ (p.χ.symm ζ) ξ +
          fderiv ℝ (fun z => f (.inr i) (p.χ.symm z)) ζ ξ) (v : Tan ι {j // Z.free j}) :
    Z.redVel p t y v = fun l => rv Z f l t y v := by
  have h0 := fun j => (p j).χ.map_source (hp j)
  have h1 := fun j => (p j).χ.left_inv (hp j)
  funext l
  rw [ProductCycle.redVel, rv, add1, smul1, gF, dU_sum _ fun j _ => Sm.pull0 Z (hf l) j, Pi.sub_apply, Finset.sum_apply]
  have h3 : ∀ j, dU (pull0 Z (f l) j) t y v = fderiv ℝ (fun z => f l ((p j).χ.symm z)) ((p j).χ (Z.pins t y j))
      (Z.pinVel t y j (p j).χ v) := fun j => dU_pull0 Z (hf l) j t y v (p j).hol (hp j)
  rcases l with i | i
  · have h2 : ∀ j, fderiv ℝ (p j).β ((p j).χ (Z.pins t y j)) (Z.pinVel t y j (p j).χ v) (.inl i) =
        pull1 Z (R.basis.e (.inr i)) j t y v + dU (pull0 Z (f (.inl i)) j) t y v := fun j => by
      rw [(hab (p j) _ (h0 j) _ i).1, h1, pull1_chart Z _ j t y v (p j).hol (hp j), h3]
    simp only [h2, Finset.sum_add_distrib, ab_inl]
    ring
  · have h2 : ∀ j, fderiv ℝ (p j).β ((p j).χ (Z.pins t y j)) (Z.pinVel t y j (p j).χ v) (.inr i) =
        -pull1 Z (R.basis.e (.inl i)) j t y v + dU (pull0 Z (f (.inr i)) j) t y v := fun j => by
      rw [(hab (p j) _ (h0 j) _ i).2, h1, pull1_chart Z _ j t y v (p j).hol (hp j), h3]
    simp only [h2, Finset.sum_add_distrib, Finset.sum_neg_distrib, ab_inr]
    ring

omit hf in
include hfc hhc hp in
theorem lineTerm_eq (hcu : ∀ (p : PointFamily R o r) (ζ : ℂ), ζ ∈ p.χ.target → ∀ ξ ξ' : ℂ, p.curv ζ ξ ξ' =
          ((-(R.h.dens p.χ ζ * (conj ξ * ξ').im / (2 * Real.pi)) + ∑ i,
            (fderiv ℝ (fun z => fc i (p.χ.symm z)) ζ ξ * fderiv ℝ (fun z => hc i (p.χ.symm z)) ζ ξ' -
              fderiv ℝ (fun z => fc i (p.χ.symm z)) ζ ξ' * fderiv ℝ (fun z => hc i (p.χ.symm z)) ζ ξ) : ℝ) : ℂ))
    (u v : Tan ι {j // Z.free j}) : Z.lineTerm N p t y u v = ((mu Z fc hc N t y u v : ℝ) : ℂ) := by
  have h0 := fun j => (p j).χ.map_source (hp j)
  have h1 : ∀ j, (p j).curv ((p j).χ (Z.pins t y j)) (Z.pinVel t y j (p j).χ u) (Z.pinVel t y j (p j).χ v) =
      ((-(1 / (2 * Real.pi)) * pull2 Z j t y u v +
        ∑ i, wd (dU (pull0 Z (fc i) j)) (dU (pull0 Z (hc i) j)) t y u v : ℝ) : ℂ) := fun j => by
    rw [hcu _ _ (h0 j), pull2_chart Z j t y u v (p j).hol (hp j)]
    congr 2
    · ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [wd_apply, dU_pull0 Z (hfc i) j t y u (p j).hol (hp j), dU_pull0 Z (hfc i) j t y v (p j).hol (hp j),
        dU_pull0 Z (hhc i) j t y u (p j).hol (hp j), dU_pull0 Z (hhc i) j t y v (p j).hol (hp j)]
      ring
  rw [ProductCycle.lineTerm, Finset.sum_congr rfl fun j _ => h1 j, ← ofReal_natCast, ← ofReal_sum, ← ofReal_mul,
    mu, add2, smul2, smul2, eF, sum2, sum2]
  congr 1
  simp only [sum2, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

end State

end CycleChern

namespace CycleChern

/-! ### A curvature plus a scalar -/

/-! ### The mean over the fluxes under the integral -/

section Swap

variable {R : RefSurface} {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} {Z : ProductCycle R k ι}

theorem pins_cont (j : Fin k) : Continuous fun x : (ι → ℝ) × ({j // Z.free j} → R.X) => Z.pins x.1 x.2 j := by
  by_cases hj : Z.free j
  · simp only [pins_free Z _ _ hj]
    exact (continuous_apply _).comp continuous_snd
  · simp only [pins_fixed Z _ _ hj]
    exact (Z.x_smooth j).continuous.comp continuous_fst

variable (Z) in
/-- The points of the cycle, with a flux. -/
abbrev PX : Type := (Fin R.g ⊕ Fin R.g → ℝ) × (ι → ℝ) × ({j // Z.free j} → R.X)

section Alt

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {V : (Fin R.g ⊕ Fin R.g → ℝ) → F →L[ℂ] F}

/-- The Chern character of the pulled back curvature plus a scalar is a form of the top degree. -/
theorem chern_scale (c : Fin R.g ⊕ Fin R.g → ℝ) (rr : Fin R.g ⊕ Fin R.g → Tan ι κ →L[ℝ] ℝ)
    (μ : Tan ι κ →L[ℝ] Tan ι κ →L[ℝ] ℝ) {m : ℕ} (q : Fin m × Fin 2 ≃ ι ⊕ (κ × Fin 2)) (T : Tan ι κ →ₗ[ℝ] Tan ι κ) :
    chernChar (rg (V c)) m (fun i i' => chern V c (fun l => rr l (T (tanBasis (q i)))) (fun l => rr l (T (tanBasis (q i')))) +
        ((μ (T (tanBasis (q i))) (T (tanBasis (q i'))) : ℝ) : ℂ) • V c) =
      ((LinearMap.det T : ℝ) : ℂ) * chernChar (rg (V c)) m (fun i i' =>
        chern V c (fun l => rr l (tanBasis (q i))) (fun l => rr l (tanBasis (q i'))) +
          ((μ (tanBasis (q i)) (tanBasis (q i')) : ℝ) : ℂ) • V c) := by
  let L : Tan ι κ →ₗ[ℝ] Fin R.g ⊕ Fin R.g → ℝ := LinearMap.pi fun l => (rr l : Tan ι κ →ₗ[ℝ] ℝ)
  let Ω : Tan ι κ →ₗ[ℝ] Tan ι κ →ₗ[ℝ] F →L[ℂ] F := LinearMap.mk₂ ℝ
    (fun u v => chernB V c (L u) (L v) + (μ u v) • V c)
    (fun u u' v => by simp only [map_add, LinearMap.add_apply, _root_.add_apply, add_smul]; abel)
    (fun a u v => by simp only [map_smul, LinearMap.smul_apply, _root_.smul_apply, smul_add, smul_eq_mul, mul_smul])
    (fun u v v' => by simp only [map_add, add_smul]; abel)
    (fun a u v => by simp only [map_smul, smul_add, smul_eq_mul, mul_smul])
  obtain ⟨A, hA⟩ := exists_form (rg (V c)) Ω m
  have hA' : ∀ v, A v = chernChar (rg (V c)) m (fun i i' => chern V c (fun l => rr l (v i)) (fun l => rr l (v i')) +
      ((μ (v i) (v i') : ℝ) : ℂ) • V c) := fun v => by
    rw [hA]
    rfl
  have h := alt_scale q A T
  rw [hA', hA'] at h
  exact h

end Alt

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {V : (Fin R.g ⊕ Fin R.g → ℝ) → F →L[ℂ] F} (hV : ContDiff ℝ ∞ V)
  (hP : ∀ c, IsStarProjection (V c)) (hf : ∀ c, FiniteDimensional ℂ (LinearMap.range (V c : F →ₗ[ℂ] F)))
  {rr : Fin R.g ⊕ Fin R.g → Form1 R ι {j // Z.free j}} (hrr : ∀ l, Cl (rr l)) {μ : Form2 R ι {j // Z.free j}} (hμ : Cl2 μ)
  {m : ℕ} (q : Fin m × Fin 2 ≃ ι ⊕ ({j // Z.free j} × Fin 2))
  {o : R.X} {r : R.X → ℝ} (hr : IsPoleWeight o r)
  {G : (Fin R.g ⊕ Fin R.g → ℝ) → (ι → ℝ) → ({j // Z.free j} → R.X) → ℂ}
  (hG : ∀ u t y (p : Fin k → PointFamily R o r), (∀ j, Z.pins t y j ∈ (p j).χ.source) →
    G u t y = chernChar (rg (V (Z.redFlux p t y + u))) m (fun i i' =>
      chern V (Z.redFlux p t y + u) (fun l => rr l t y (tanBasis (q i))) (fun l => rr l t y (tanBasis (q i'))) +
        ((μ t y (tanBasis (q i)) (tanBasis (q i')) : ℝ) : ℂ) • V (Z.redFlux p t y + u)))

include hV hP hf in
/-- The Chern character is a continuous function of the point and of the values. -/
theorem chern_joint (m : ℕ) : Continuous fun x : (Fin R.g ⊕ Fin R.g → ℝ) ×
    (Fin m × Fin 2 → Fin R.g ⊕ Fin R.g → ℝ) × (Fin m × Fin 2 → Fin m × Fin 2 → ℝ) =>
      chernChar (rg (V x.1)) m fun i i' => chern V x.1 (x.2.1 i) (x.2.1 i') + ((x.2.2 i i' : ℝ) : ℂ) • V x.1 := by
  refine chernChar_continuous hV hP hf continuous_fst fun i i' => ?_
  have h1 : Continuous fun x : (Fin R.g ⊕ Fin R.g → ℝ) ×
      (Fin m × Fin 2 → Fin R.g ⊕ Fin R.g → ℝ) × (Fin m × Fin 2 → Fin m × Fin 2 → ℝ) => ((x.2.2 i i' : ℝ) : ℂ) := by
    fun_prop
  exact (chern_cont hV continuous_fst (by fun_prop) (by fun_prop)).add (h1.smul (hV.continuous.comp continuous_fst))

include hV hP hf hrr hμ hr hG

theorem quot_cont : Continuous fun x : (Fin R.g ⊕ Fin R.g → ℝ) × (ι → ℝ) × ({j // Z.free j} → R.X) =>
    G x.1 x.2.1 x.2.2 / ((dn x.2.2 : ℝ) : ℂ) := by
  refine continuous_iff_continuousAt.2 ?_
  rintro ⟨u₀, t₀, y₀⟩
  choose p hp using fun j => exists_pointFamily R o r hr (Z.pins t₀ y₀ j)
  set χ : {j // Z.free j} → OpenPartialHomeomorph R.X ℂ := fun j => chartAt ℂ (y₀ j) with hχd
  have hχ : ∀ j, HolChart (χ j) := fun j => holChart_chartAt _
  let x₀ : PX Z := (u₀, t₀, y₀)
  -- the coordinates of the points
  let z : PX Z → Tan ι {j // Z.free j} := fun x => (x.2.1, fun j => χ j (x.2.2 j))
  have hz : ContinuousAt z x₀ := by
    refine ContinuousAt.prodMk (by fun_prop) (continuousAt_pi.2 fun j => ?_)
    have h1 : ContinuousAt (χ j) (y₀ j) := (χ j).continuousAt (mem_chart_source ℂ _)
    exact ContinuousAt.comp (g := χ j) (f := fun x : PX Z => x.2.2 j) h1 (by fun_prop)
  have hz₀ : z x₀ ∈ dm ι χ := mem_dm t₀ y₀
  let c : PX Z → Fin R.g ⊕ Fin R.g → ℝ := fun x => Z.redFlux p x.2.1 x.2.2 + x.1
  have hc : ContinuousAt c x₀ := by
    refine ContinuousAt.add (ContinuousAt.sub ?_ ?_) (by fun_prop)
    · exact (Z.c_smooth.continuous.comp (continuous_fst.comp continuous_snd)).continuousAt
    · refine tendsto_finsetSum _ fun j _ => ?_
      have h1 : ContinuousAt (p j).β ((p j).χ (Z.pins t₀ y₀ j)) :=
        ((p j).β_smooth.continuousOn).continuousAt ((p j).χ.open_target.mem_nhds ((p j).χ.map_source (hp j)))
      have h2 : ContinuousAt (p j).χ (Z.pins t₀ y₀ j) := (p j).χ.continuousAt (hp j)
      have h3 : ContinuousAt (fun x : PX Z => Z.pins x.2.1 x.2.2 j) x₀ :=
        ((pins_cont j).comp continuous_snd).continuousAt
      have h4 : ContinuousAt (fun x : PX Z => (p j).χ (Z.pins x.2.1 x.2.2 j)) x₀ :=
        ContinuousAt.comp (g := (p j).χ) h2 h3
      exact ContinuousAt.comp (g := (p j).β) h1 h4
  let H : PX Z → ℂ := fun x => chernChar (rg (V (c x))) m fun i i' =>
    chern V (c x) (fun l => w1 (rr l) χ (tanBasis (q i)) (z x)) (fun l => w1 (rr l) χ (tanBasis (q i')) (z x)) +
      ((w2 μ χ (tanBasis (q i)) (tanBasis (q i')) (z x) : ℝ) : ℂ) • V (c x)
  have hH : ContinuousAt H x₀ := by
    have h1 : ∀ l v, ContinuousAt (fun x => w1 (rr l) χ v (z x)) x₀ := fun l v =>
      ContinuousAt.comp (g := w1 (rr l) χ v) ((((hrr l).smooth χ hχ v).continuousOn).continuousAt
        ((dm_open χ).mem_nhds hz₀)) hz
    have h2 : ∀ v v', ContinuousAt (fun x => w2 μ χ v v' (z x)) x₀ := fun v v' =>
      ContinuousAt.comp (g := w2 μ χ v v') (((hμ.smooth χ hχ v v').continuousOn).continuousAt
        ((dm_open χ).mem_nhds hz₀)) hz
    have h3 : ContinuousAt (fun x : PX Z => (c x, (fun (i : Fin m × Fin 2) l => w1 (rr l) χ (tanBasis (q i)) (z x)),
        fun i i' : Fin m × Fin 2 => w2 μ χ (tanBasis (q i)) (tanBasis (q i')) (z x))) x₀ :=
      hc.prodMk ((continuousAt_pi.2 fun i => continuousAt_pi.2 fun l => h1 l _).prodMk
        (continuousAt_pi.2 fun i => continuousAt_pi.2 fun i' => h2 _ _))
    have h4 := ContinuousAt.comp (x := x₀) ((chern_joint hV hP hf m).continuousAt) h3
    exact h4
  have hD : ContinuousAt (fun x : PX Z => ((∏ j, R.h.dens (χ j) (χ j (x.2.2 j)) : ℝ) : ℂ)) x₀ := by
    refine continuous_ofReal.continuousAt.comp (tendsto_finsetProd _ fun j _ => ?_)
    have h1 : ContinuousAt (R.h.dens (χ j)) (χ j (y₀ j)) :=
      (R.h.contDiffAt (hχ j) ((χ j).map_source (mem_chart_source ℂ _))).continuousAt
    exact ContinuousAt.comp (g := R.h.dens (χ j)) h1 ((continuousAt_pi.1 (hz.snd)) j)
  have hD₀ : ((∏ j, R.h.dens (χ j) (χ j (y₀ j)) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Finset.prod_pos fun j _ => R.h.pos _ (hχ j) _ ((χ j).map_source (mem_chart_source ℂ _))).ne'
  refine (hH.div hD hD₀).congr ?_
  have e1 : ∀ᶠ x in 𝓝 x₀, ∀ j, x.2.2 j ∈ (χ j).source := by
    refine Filter.eventually_all.2 fun j => ?_
    have h1 : ContinuousAt (fun x : PX Z => x.2.2 j) x₀ := by fun_prop
    exact h1.eventually ((χ j).open_source.mem_nhds (mem_chart_source ℂ _))
  have e2 : ∀ᶠ x in 𝓝 x₀, ∀ j, Z.pins x.2.1 x.2.2 j ∈ (p j).χ.source := by
    refine Filter.eventually_all.2 fun j => ?_
    exact ((pins_cont j).comp continuous_snd).continuousAt.eventually ((p j).χ.open_source.mem_nhds (hp j))
  filter_upwards [e1, e2] with x h1 h2
  obtain ⟨u, t, y⟩ := x
  have h3 : pt χ (fun j => χ j (y j)) = y := funext fun j => (χ j).left_inv (h1 j)
  have h4 : (fun j => χ j (y j)) ∈ tg χ := fun j _ => (χ j).map_source (h1 j)
  have h5 := dn_chart (ι := ι) hχ h4
  rw [h3] at h5
  have h6 := chern_scale (V := V) (Z.redFlux p t y + u) (fun l => rr l t y) (μ t y) q
    ((tanMap χ y : Tan ι {j // Z.free j} →L[ℝ] Tan ι {j // Z.free j}) : Tan ι {j // Z.free j} →ₗ[ℝ] Tan ι {j // Z.free j})
  have h7 : H (u, t, y) = ((jac ι χ y : ℝ) : ℂ) * G u t y := by
    rw [hG u t y p h2]
    refine Eq.trans ?_ h6
    change chernChar _ m _ = _
    simp only [w1, w2, z, c, h3]
    rfl
  have h8 : 0 < jac ι χ y := by
    have k1 : 0 < ∏ j, R.h.dens (χ j) (χ j (y j)) :=
      Finset.prod_pos fun j _ => R.h.pos _ (hχ j) _ ((χ j).map_source (h1 j))
    rw [h5] at k1
    exact pos_of_mul_pos_right k1 (dn_pos y).le
  change H (u, t, y) / ((∏ j, R.h.dens (χ j) (χ j (y j)) : ℝ) : ℂ) = G u t y / ((dn y : ℝ) : ℂ)
  rw [h7, h5, ofReal_mul]
  have h9 : ((jac ι χ y : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h8.ne'
  have h10 : ((dn y : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (dn_pos y).ne'
  field_simp

/-- **Fubini**: the mean over the fluxes can be taken under the integral over the cycle. -/
theorem mean_swap : ∫ u in Icc (0 : Fin R.g ⊕ Fin R.g → ℝ) 1, cycleInt R (G u) =
    cycleInt R fun t y => ∫ u in Icc (0 : Fin R.g ⊕ Fin R.g → ℝ) 1, G u t y := by
  have hq := quot_cont hV hP hf hrr hμ q hr hG
  have : SecondCountableTopology R.X := ChartedSpace.secondCountable_of_sigmaCompact ℂ R.X
  set D : (Fin R.g ⊕ Fin R.g → ℝ) → (ι → ℝ) × ({j // Z.free j} → R.X) → ℂ :=
    fun u x => G u x.1 x.2 / ((dn x.2 : ℝ) : ℂ) with hDd
  have hc : ∀ f : (ι → ℝ) → ({j // Z.free j} → R.X) → ℂ, cycleInt R f =
      ∫ t in Icc (0 : ι → ℝ) 1, ∫ y, f t y / ((dn y : ℝ) : ℂ) ∂areaM {j // Z.free j} R := fun f => by
    simp only [cycleInt, dn, ofReal_prod]
  let ν : Measure ((ι → ℝ) × ({j // Z.free j} → R.X)) :=
    ((volume : Measure (ι → ℝ)).restrict (Icc 0 1)).prod (areaM {j // Z.free j} R)
  have hν : ν = ((volume : Measure (ι → ℝ)).prod (areaM {j // Z.free j} R)).restrict (Icc 0 1 ×ˢ univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hD1 : ∀ u, Integrable (D u) ν := fun u => by
    rw [hν]
    have h1 : Continuous (D u) := hq.comp (continuous_const.prodMk continuous_id)
    exact h1.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)
  have hD2 : Integrable (Function.uncurry D) (((volume : Measure (Fin R.g ⊕ Fin R.g → ℝ)).restrict (Icc 0 1)).prod ν) := by
    rw [hν, Measure.prod_restrict]
    exact hq.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_univ))
  have h1 : ∀ u, cycleInt R (G u) = ∫ x, D u x ∂ν := fun u => by
    rw [hc, integral_prod _ (hD1 u)]
  have h2 : cycleInt R (fun t y => ∫ u in Icc (0 : Fin R.g ⊕ Fin R.g → ℝ) 1, G u t y) =
      ∫ x, (∫ u in Icc (0 : Fin R.g ⊕ Fin R.g → ℝ) 1, D u x) ∂ν := by
    have h3 := integral_prod _ hD2.integral_prod_right
    rw [hc]
    refine Eq.trans ?_ h3.symm
    simp only [Function.uncurry, hDd, integral_div]
  rw [h2]
  simp only [h1]
  exact integral_integral_swap hD2

end Swap

end CycleChern

namespace CycleChern

/-! ### The homotopy in the flux, and the forms of the bundle of ground states -/

section Bundle

section Gauges

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

theorem gauge_zero : IsGauge (0 : closedForms X) fun _ => 1 := by
  refine ⟨fun _ => norm_one, fun χ _ => contDiffOn_const, fun χ _ z _ => ?_⟩
  have h : (0 : closedForms X).1 χ z = 0 := rfl
  rw [dbarC_const, h]; simp

theorem gauge_nat {a : closedForms X} {G : X → ℂ} (h : IsGauge a G) (n : ℕ) : ∃ G', IsGauge ((n : ℝ) • a) G' := by
  induction n with
  | zero => exact ⟨_, by simpa using gauge_zero (X := X)⟩
  | succ n ih =>
    obtain ⟨G', h'⟩ := ih
    refine ⟨fun x => G' x * G x, ?_⟩
    rw [Nat.cast_succ, add_smul, one_smul]
    exact HigherGenus.gauge_mul h' h

theorem gauge_int {a : closedForms X} {G : X → ℂ} (h : IsGauge a G) (n : ℤ) : ∃ G', IsGauge ((n : ℝ) • a) G' := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact gauge_nat h n
  · obtain ⟨G', h'⟩ := gauge_nat h n
    refine ⟨fun x => conj (G' x), ?_⟩
    have h1 : (((-(n : ℤ) : ℤ)) : ℝ) • a = -((n : ℝ) • a) := by
      push_cast
      exact neg_smul (n : ℝ) a
    rw [h1]
    exact Protect.gauge_conj h'

theorem gauge_sum {A : Type*} (s : Finset A) {a : A → closedForms X} (h : ∀ l ∈ s, ∃ G, IsGauge (a l) G) :
    ∃ G, IsGauge (∑ l ∈ s, a l) G := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_, by simpa using gauge_zero (X := X)⟩
  | insert l s hl ih =>
    obtain ⟨G, h1⟩ := h l (Finset.mem_insert_self l s)
    obtain ⟨G', h2⟩ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    exact ⟨_, by rw [Finset.sum_insert hl]; exact HigherGenus.gauge_mul h1 h2⟩

end Gauges

variable {R : RefSurface} {A : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}

/-- The cycle with the fluxes shifted by the constant `u`. -/
def shift (Z : ProductCycle R k ι) (u : Fin R.g ⊕ Fin R.g → ℝ) : ProductCycle R k ι :=
  { Z with
    c := fun t => Z.c t + u
    c_smooth := Z.c_smooth.add contDiff_const
    c_per := fun i l => by
      obtain ⟨n, hn⟩ := Z.c_per i l
      exact ⟨n, fun t => by rw [Pi.add_apply, Pi.add_apply, hn]; ring⟩ }

variable {M : MagLine R A} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (W : FockRep M.Space F) (N : ℕ) (a : closedForms R.X)

/-- The ground projections over the cycle. -/
def gP (Z : ProductCycle R k ι) (t : ι → ℝ) (y : {j // Z.free j} → R.X) : F →L[ℂ] F :=
  M.P W (a + ∑ l, Z.c t l • R.basis.e l) (divisor (Z.pins t y)) N

/-- The form of `cycle_chern`. -/
def gI (Z : ProductCycle R k ι) (m : ℕ) (q : Fin m × Fin 2 ≃ ι ⊕ ({j // Z.free j} × Fin 2)) (t : ι → ℝ)
    (y : {j // Z.free j} → R.X) : ℂ :=
  chernChar (M.ground W (a + ∑ l, Z.c t l • R.basis.e l) (divisor (Z.pins t y)) N).topologicalClosure m
    fun i i' => chern (M.basisPlot W N a fun j => chartAt ℂ (Z.pins t y j))
      (Z.c t, fun j => chartAt ℂ (Z.pins t y j) (Z.pins t y j)) (Z.tangent t y (q i)) (Z.tangent t y (q i'))

variable {W N a}

theorem chern_comp {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
    [NormedSpace ℝ V'] {Φ : V → F →L[ℂ] F} {f : V' → V} {f' : V' →L[ℝ] V} {p : V'}
    (hΦ : DifferentiableAt ℝ Φ (f p)) (hf : HasFDerivAt f f' p) (u v : V') :
    chern (fun q => Φ (f q)) p u v = chern Φ (f p) (f' u) (f' v) := by
  have h : HasFDerivAt (fun q => Φ (f q)) ((fderiv ℝ Φ (f p)).comp f') p := hΦ.hasFDerivAt.comp p hf
  simp only [chern, curvature, h.fderiv, ContinuousLinearMap.comp_apply]

theorem rg_starProjection (G : Submodule ℂ F) :
    rg (G.topologicalClosure.starProjection : F →L[ℂ] F) = G.topologicalClosure := by
  have h1 : LinearMap.range ((G.topologicalClosure.starProjection : F →L[ℂ] F) : F →ₗ[ℂ] F) = G.topologicalClosure := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact Submodule.starProjection_apply_mem _ y
    · intro hx
      exact ⟨x, Submodule.starProjection_eq_self_iff.2 hx⟩
  rw [rg, h1]
  exact G.isClosed_topologicalClosure.submodule_topologicalClosure_eq

theorem chernChar_congr {G G' : Submodule ℂ F} [G.HasOrthogonalProjection] [G'.HasOrthogonalProjection] (h : G = G')
    {m : ℕ} {X X' : Fin m × Fin 2 → Fin m × Fin 2 → F →L[ℂ] F} (hX : ∀ i i', X i i' = X' i i') :
    chernChar G m X = chernChar G' m X' := by
  obtain rfl : X = X' := funext fun i => funext fun i' => hX i i'
  subst h
  rfl

variable {Z : ProductCycle R k ι}
  (hs : ∀ χ : Fin k → OpenPartialHomeomorph R.X ℂ, (∀ j, HolChart (χ j)) →
    ContDiffOn ℝ ∞ (M.basisPlot W N a χ) (univ ×ˢ univ.pi fun j => (χ j).target))
include hs

/-- The ground projections in charts are the plot of the ground projections, in the coordinates of the pins. -/
theorem gP_near (u : Fin R.g ⊕ Fin R.g → ℝ) {χ : {j // Z.free j} → OpenPartialHomeomorph R.X ℂ}
    (hχ : ∀ j, HolChart (χ j)) (s₀ : ℝ) {p : Tan ι {j // Z.free j}} (hp : p ∈ dm ι χ)
    {χ' : Fin k → OpenPartialHomeomorph R.X ℂ} (hχ' : ∀ j, HolChart (χ' j))
    (h : ∀ j, Z.pins p.1 (pt χ p.2) j ∈ (χ' j).source) :
    ((fun x : ℝ × Tan ι {j // Z.free j} => M.P W (a + ∑ l, (Z.c x.2.1 + x.1 • u) l • R.basis.e l)
        (divisor (Z.pins x.2.1 (pt χ x.2.2))) N) =ᶠ[𝓝 (s₀, p)]
      fun x => M.basisPlot W N a χ' (Z.c x.2.1 + x.1 • u, fun j => pc Z χ (χ' j) j x.2)) ∧
    ContDiffAt ℝ ∞ (M.basisPlot W N a χ') (Z.c p.1 + s₀ • u, fun j => pc Z χ (χ' j) j p) ∧
    ContDiffAt ℝ ∞ (fun x : ℝ × Tan ι {j // Z.free j} =>
      ((Z.c x.2.1 + x.1 • u, fun j => pc Z χ (χ' j) j x.2) : (Fin R.g ⊕ Fin R.g → ℝ) × (Fin k → ℂ))) (s₀, p) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ∀ᶠ x : ℝ × Tan ι {j // Z.free j} in 𝓝 (s₀, p), ∀ j, Z.pins x.2.1 (pt χ x.2.2) j ∈ (χ' j).source :=
      Filter.eventually_all.2 fun j =>
        (continuous_snd.tendsto ((s₀, p) : ℝ × Tan ι {j // Z.free j})).eventually (pins_ev hχ hp (h j))
    filter_upwards [h1] with x hx
    have h2 : (fun j => (χ' j).symm (pc Z χ (χ' j) j x.2)) = Z.pins x.2.1 (pt χ x.2.2) :=
      funext fun j => (χ' j).left_inv (hx j)
    rw [MagLine.basisPlot]
    dsimp only
    rw [h2]
  · refine (hs χ' hχ').contDiffAt ((isOpen_univ.prod (isOpen_set_pi finite_univ fun j _ =>
      (χ' j).open_target)).mem_nhds ⟨mem_univ _, fun j _ => (χ' j).map_source (h j)⟩)
  · refine ContDiffAt.prodMk ?_ (contDiffAt_pi.2 fun j => ?_)
    · exact ((Z.c_smooth.comp (contDiff_fst.comp contDiff_snd)).add (contDiff_fst.smul contDiff_const)).contDiffAt
    · exact ContDiffAt.comp (g := pc Z χ (χ' j) j) ((s₀, p) : ℝ × Tan ι {j // Z.free j})
        (pc_smooth hχ (hχ' j) hp (h j)) contDiffAt_snd

/-- The Chern character form of the projected connection is the form of the plot. -/
theorem chernInt_eq (E : CycleConn R ι {j // Z.free j} F) (hE : ∀ t y, E.Φ t y = gP W N a Z t y)
    (hθ : ∀ t y, E.θ t y = 0) (m : ℕ) (q : Fin m × Fin 2 ≃ ι ⊕ ({j // Z.free j} × Fin 2)) :
    E.chernInt m q = cycleInt R (gI W N a Z m q) := by
  rw [CycleConn.chernInt]
  congr 1
  funext t y
  rw [gI]
  refine chernChar_congr ?_ fun i i' => ?_
  · rw [hE, gP]
    exact rg_starProjection _
  set χ : {j // Z.free j} → OpenPartialHomeomorph R.X ℂ := fun j => chartAt ℂ (y j) with hχd
  have hχ : ∀ j, HolChart (χ j) := fun j => holChart_chartAt _
  set p : Tan ι {j // Z.free j} := (t, fun j => chartAt ℂ (y j) (y j)) with hpd
  have hp : p ∈ dm ι χ := mem_dm t y
  have hpt : pt χ p.2 = y := pt_chartAt y
  have h0 : E.chartθ χ = fun _ => 0 := funext fun x => by
    rw [CycleConn.chartθ, hθ]
    exact ContinuousLinearMap.zero_comp _
  have h1 : E.chernAt t y (tanBasis (q i)) (tanBasis (q i')) =
      chern (E.chartΦ χ) p (tanBasis (q i)) (tanBasis (q i')) := by
    change (I / (2 * Real.pi)) • (curvature (E.chartΦ χ) p (tanBasis (q i)) (tanBasis (q i')) +
      E.Φ t y * (fderiv ℝ (E.chartθ χ) p (tanBasis (q i)) (tanBasis (q i')) -
        fderiv ℝ (E.chartθ χ) p (tanBasis (q i')) (tanBasis (q i))) * E.Φ t y +
      (E.θ t y (tanBasis (q i)) * E.θ t y (tanBasis (q i')) -
        E.θ t y (tanBasis (q i')) * E.θ t y (tanBasis (q i)))) = _
    rw [h0, hθ, chern]
    simp
  let χ' : Fin k → OpenPartialHomeomorph R.X ℂ := fun j => chartAt ℂ (Z.pins t y j)
  have hχ' : ∀ j, HolChart (χ' j) := fun j => holChart_chartAt _
  have hsrc : ∀ j, Z.pins p.1 (pt χ p.2) j ∈ (χ' j).source := fun j => by
    rw [hpt]; exact mem_chart_source ℂ _
  obtain ⟨k1, k2, k3⟩ := gP_near hs 0 hχ 0 hp hχ' hsrc
  let g : Tan ι {j // Z.free j} → (Fin R.g ⊕ Fin R.g → ℝ) × (Fin k → ℂ) := fun x => (Z.c x.1, fun j => pc Z χ (χ' j) j x)
  have h2 : E.chartΦ χ =ᶠ[𝓝 p] fun x => M.basisPlot W N a χ' (g x) := by
    have h3 : Continuous fun x : Tan ι {j // Z.free j} => ((0, x) : ℝ × Tan ι {j // Z.free j}) := by fun_prop
    filter_upwards [(h3.tendsto p).eventually k1] with x hx
    rw [CycleConn.chartΦ, hE, gP]
    simpa using hx
  have hg : HasFDerivAt g ((fderiv ℝ Z.c t).comp (ContinuousLinearMap.fst ℝ _ _) |>.prod
      (ContinuousLinearMap.pi fun j => fderiv ℝ (pc Z χ (χ' j) j) p)) p := by
    refine HasFDerivAt.prodMk ?_ (hasFDerivAt_pi.2 fun j => ?_)
    · exact ((Z.c_smooth.differentiable (by simp) t).hasFDerivAt).comp p hasFDerivAt_fst
    · exact ((pc_smooth hχ (hχ' j) hp (hsrc j)).differentiableAt (by simp)).hasFDerivAt
  have h4 : ∀ b, ((fderiv ℝ Z.c t).comp (ContinuousLinearMap.fst ℝ _ _) |>.prod
      (ContinuousLinearMap.pi fun j => fderiv ℝ (pc Z χ (χ' j) j) p)) (tanBasis b) = Z.tangent t y b := by
    intro b
    refine Prod.ext (tangent_fst Z t y b).symm (funext fun j => ?_)
    rw [tangent_snd, pinVel_eq (hχ' j) t y (mem_chart_source ℂ _)]
    rfl
  have h5 : g p = (Z.c t, fun j => chartAt ℂ (Z.pins t y j) (Z.pins t y j)) := by
    refine Prod.ext rfl (funext fun j => ?_)
    change χ' j (Z.pins p.1 (pt χ p.2) j) = _
    rw [hpt]
  have h6 : DifferentiableAt ℝ (M.basisPlot W N a χ') (g p) := by
    have h7 := k2.differentiableAt (n := ∞) (by simp)
    simpa using h7
  have h7 : chern (E.chartΦ χ) p (tanBasis (q i)) (tanBasis (q i')) =
      chern (fun x => M.basisPlot W N a χ' (g x)) p (tanBasis (q i)) (tanBasis (q i')) := by
    simp only [chern, curvature, h2.fderiv_eq, h2.self_of_nhds]
  rw [h1, h7, chern_comp h6 hg, h4, h4, h5]

/-- A shift of the flux by a constant does not change the integral. -/
theorem shift_eq (B : ∀ n : Fin R.g ⊕ Fin R.g → ℤ, ∃ Γ : F ≃ₗᵢ[ℂ] F, ∀ (c : Fin R.g ⊕ Fin R.g → ℝ)
      (D : R.X →₀ ℕ) ψ, M.P W (a + ∑ l, (c + fun l => (n l : ℝ)) l • R.basis.e l) D N (Γ ψ) =
        Γ (M.P W (a + ∑ l, c l • R.basis.e l) D N ψ))
    (hfin : ∀ (c : Fin R.g ⊕ Fin R.g → ℝ) (z : Fin k → R.X), FiniteDimensional ℂ
      (LinearMap.range (M.P W (a + ∑ l, c l • R.basis.e l) (divisor z) N : F →ₗ[ℂ] F)))
    (u : Fin R.g ⊕ Fin R.g → ℝ) (m : ℕ) (q : Fin m × Fin 2 ≃ ι ⊕ ({j // Z.free j} × Fin 2)) :
    cycleInt R (gI W N a Z m q) = cycleInt R (gI W N a (shift Z u) m q) := by
  choose n hn using Z.c_per
  choose Γ hΓ using fun i => B (n i)
  let H : ℝ → CycleConn R ι {j // Z.free j} F := fun s =>
    { Φ := fun t y => M.P W (a + ∑ l, (Z.c t + s • u) l • R.basis.e l) (divisor (Z.pins t y)) N
      θ := fun _ _ => 0
      proj := fun t y => isStarProjection_starProjection
      fin := fun t y => hfin _ _
      comp := fun t y v => by simp
      Γ := Γ
      per := fun i t y ψ => by
        refine ⟨?_, fun v => by simp⟩
        have h1 : Z.c (t + Pi.single i 1) + s • u = (Z.c t + s • u) + fun l => (n i l : ℝ) := by
          funext l
          simp only [Pi.add_apply, hn i l t]
          ring
        rw [pins_per, h1, hΓ] }
  have h1 := chernWeil H (fun _ => rfl) (fun χ hχ => ⟨?_, ?_⟩) m q
  · rw [chernInt_eq hs (H 0) (fun t y => ?_) (fun _ _ => rfl)] at h1
    · have h2 := chernInt_eq (Z := shift Z u) hs (H 1) (fun t y => ?_) (fun _ _ => rfl) m q
      · exact h1.trans h2
      · change M.P W (a + ∑ l, (Z.c t + (1 : ℝ) • u) l • R.basis.e l) (divisor (Z.pins t y)) N = _
        rw [one_smul]
        rfl
    · change M.P W (a + ∑ l, (Z.c t + (0 : ℝ) • u) l • R.basis.e l) (divisor (Z.pins t y)) N = _
      rw [zero_smul, add_zero]
      rfl
  · rintro ⟨s₀, p⟩ ⟨-, hp⟩
    let χ' : Fin k → OpenPartialHomeomorph R.X ℂ := fun j => chartAt ℂ (Z.pins p.1 (pt χ p.2) j)
    obtain ⟨k1, k2, k3⟩ := gP_near hs u hχ s₀ (p := p) hp (χ' := χ') (fun j => holChart_chartAt _)
      fun j => mem_chart_source ℂ _
    exact ((ContDiffAt.comp (g := M.basisPlot W N a χ') (s₀, p) k2 k3).congr_of_eventuallyEq k1).contDiffWithinAt
  · have h2 : (fun x : ℝ × Tan ι {j // Z.free j} => (H x.1).chartθ χ x.2) = fun _ => 0 :=
      funext fun x => ContinuousLinearMap.zero_comp _
    rw [h2]
    exact contDiffOn_const

end Bundle

end CycleChern

variable {R : RefSurface} {A : ℝ}

open CycleChern in
/-- **The Chern character** (Proposition 6.1, part 4). -/
theorem cycle_chern (KZ : KlevtsovZvonkine) (M : MagLine R A) (N k : ℕ) (hN : 2 * (R.g : ℤ) - 1 < N)
    (hQ : M.Filled N k) {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (W : FockRep M.Space F) (a : closedForms R.X) (ι : Type) [Fintype ι] [DecidableEq ι]
    (Z : ProductCycle R k ι) (m : ℕ) (q : Fin m × Fin 2 ≃ ι ⊕ ({j // Z.free j} × Fin 2)) :
    Z.integral (fun t y =>
      let x := Z.pins t y
      let χ : Fin k → OpenPartialHomeomorph R.X ℂ := fun j => chartAt ℂ (x j)
      chernChar (M.ground W (a + ∑ l, Z.c t l • R.basis.e l) (divisor x) N).topologicalClosure m
        fun i i' => chern (M.basisPlot W N a χ) (Z.c t, fun j => χ j (x j))
          (Z.tangent t y (q i)) (Z.tangent t y (q i'))) =
    (3 : ℂ) ^ R.g * Z.integral (fun t y =>
      let x := Z.pins t y
      let χ : Fin k → OpenPartialHomeomorph R.X ℂ := fun j => chartAt ℂ (x j)
      (expForm m fun i i' => stateForm R N χ x (Z.tangent t y (q i)) (Z.tangent t y (q i')) : ℝ)) := by
  obtain ⟨o⟩ : Nonempty R.X := inferInstance
  obtain ⟨r, hr⟩ := exists_poleWeight o
  obtain ⟨B⟩ := exists_pinBundle KZ M N k hN hQ W a o r hr
  obtain ⟨f, hf, hab⟩ := exists_abel R o r hr
  obtain ⟨n, fc, hc, hfc, hhc, hcu⟩ := exists_pointCurv R o r hr
  have hs := fun χ hχ => B.smooth hr χ hχ
  -- the connections for the shifted cycles
  choose E h1 h2 h3 h4 h5 using fun u => exists_pinConn hr B (shift Z u)
  have hfin : ∀ (c : Fin R.g ⊕ Fin R.g → ℝ) (z : Fin k → R.X), FiniteDimensional ℂ
      (LinearMap.range (M.P W (a + ∑ l, c l • R.basis.e l) (divisor z) N : F →ₗ[ℂ] F)) := fun c z => by
    have e1 : (divisor z).degree = k := by simp [divisor]
    have e2 : Module.finrank ℂ (M.ground W (a + ∑ l, c l • R.basis.e l) (divisor z) N) = 3 ^ R.g :=
      ground_rank KZ R A M N k hN hQ W _ _ e1
    have e3 : FiniteDimensional ℂ (M.ground W (a + ∑ l, c l • R.basis.e l) (divisor z) N) :=
      Module.finite_of_finrank_pos (by rw [e2]; positivity)
    have e4 := (Submodule.closed_of_finiteDimensional
      (M.ground W (a + ∑ l, c l • R.basis.e l) (divisor z) N)).submodule_topologicalClosure_eq
    refine Submodule.finiteDimensional_of_le (S₂ := M.ground W (a + ∑ l, c l • R.basis.e l) (divisor z) N) ?_
    rintro _ ⟨ψ, rfl⟩
    have e5 := Submodule.starProjection_apply_mem
      (M.ground W (a + ∑ l, c l • R.basis.e l) (divisor z) N).topologicalClosure ψ
    exact e4 ▸ e5
  have hΓ : ∀ n : Fin R.g ⊕ Fin R.g → ℤ, ∃ Γ : F ≃ₗᵢ[ℂ] F, ∀ (c : Fin R.g ⊕ Fin R.g → ℝ)
      (D : R.X →₀ ℕ) ψ, M.P W (a + ∑ l, (c + fun l => (n l : ℝ)) l • R.basis.e l) D N (Γ ψ) =
        Γ (M.P W (a + ∑ l, c l • R.basis.e l) D N ψ) := fun n => by
    obtain ⟨G, hG⟩ := gauge_sum Finset.univ fun l _ => gauge_int (R.basis.gauge l) (n l)
    obtain ⟨-, Γ, -, -, h⟩ := B.gauge (fun l => (n l : ℝ)) G hG
    exact ⟨Γ, h⟩
  have hfV : ∀ c, FiniteDimensional ℂ (LinearMap.range (B.V c : B.F₁ →ₗ[ℂ] B.F₁)) := fun c =>
    Module.finite_of_finrank_pos (by rw [B.V_rank]; positivity)
  -- the form of the model connection, for the shift `u`
  let G : (Fin R.g ⊕ Fin R.g → ℝ) → (ι → ℝ) → ({j // Z.free j} → R.X) → ℂ := fun u t y =>
    chernChar (LinearMap.range ((E u 1).Φ t y : F →ₗ[ℂ] F)).topologicalClosure m
      fun i i' => (E u 1).chernAt t y (tanBasis (q i)) (tanBasis (q i'))
  have hG : ∀ u t y (p : Fin k → PointFamily R o r), (∀ j, Z.pins t y j ∈ (p j).χ.source) →
      G u t y = chernChar (rg (B.V (Z.redFlux p t y + u))) m (fun i i' =>
        chern B.V (Z.redFlux p t y + u) (fun l => rv Z f l t y (tanBasis (q i)))
          (fun l => rv Z f l t y (tanBasis (q i'))) +
          ((mu Z fc hc N t y (tanBasis (q i)) (tanBasis (q i')) : ℝ) : ℂ) • B.V (Z.redFlux p t y + u)) := by
    intro u t y p hp
    have e1 : (shift Z u).redFlux p t y = Z.redFlux p t y + u := by
      change Z.c t + u - _ = Z.c t - _ + u
      rw [add_sub_right_comm]
      rfl
    have e2 : ∀ v : Tan ι {j // Z.free j}, (shift Z u).redVel p t y v = fun l => rv Z f l t y v := fun v => by
      rw [← redVel_eq Z hf p hp hab]
      change fderiv ℝ (fun t => Z.c t + u) t v.1 - _ = fderiv ℝ Z.c t v.1 - _
      rw [fderiv_add_const]
      rfl
    have e3 : ∀ v v' : Tan ι {j // Z.free j}, (shift Z u).lineTerm N p t y v v' =
        ((mu Z fc hc N t y v v' : ℝ) : ℂ) :=
      lineTerm_eq Z hfc hhc N p hp fun p ζ hζ => (hcu p ζ hζ).2.2
    refine (h5 u t y p hp m fun i => tanBasis (q i)).trans (chernChar_congr (by rw [e1]) fun i i' => ?_)
    change chern B.V ((shift Z u).redFlux p t y) ((shift Z u).redVel p t y (tanBasis (q i)))
      ((shift Z u).redVel p t y (tanBasis (q i'))) +
        (shift Z u).lineTerm N p t y (tanBasis (q i)) (tanBasis (q i')) • B.V ((shift Z u).redFlux p t y) = _
    rw [e1]
    exact congrArg₂ (fun x y => x + y)
      (congrArg₂ (chern B.V (Z.redFlux p t y + u)) (e2 (tanBasis (q i))) (e2 (tanBasis (q i'))))
      (congrArg (fun z : ℂ => z • B.V (Z.redFlux p t y + u)) (e3 (tanBasis (q i)) (tanBasis (q i'))))
  -- the integral does not depend on the shift, and it is the one of the model connection
  have key : ∀ u, cycleInt R (gI W N a Z m q) = cycleInt R (G u) := fun u => by
    rw [shift_eq hs hΓ hfin u m q, ← chernInt_eq (Z := shift Z u) hs (E u 0) (h1 u 0) (h2 u) m q,
      chernWeil (E u) (h3 u) (h4 u) m q]
    rfl
  -- the mean over the shifts
  let S : (Fin R.g ⊕ Fin R.g → ℝ) →ₗ[ℝ] (Fin R.g ⊕ Fin R.g → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v => -(1 / 3) * symp u v)
      (fun u u' v => by
        rw [symp, symp, symp, ← mul_add, ← Finset.sum_add_distrib]
        congr 1; exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring)
      (fun c u v => by
        simp only [symp, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring)
      (fun u v v' => by
        rw [symp, symp, symp, ← mul_add, ← Finset.sum_add_distrib]
        congr 1; exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring)
      (fun c u v => by
        simp only [symp, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring)
  have hmean : ∀ t y, ∫ u in Icc (0 : Fin R.g ⊕ Fin R.g → ℝ) 1, G u t y =
      (3 : ℂ) ^ R.g * ((expForm m fun i i' => mF Z f fc hc N t y (tanBasis (q i)) (tanBasis (q i')) : ℝ) : ℂ) := by
    intro t y
    choose p hp using fun j => exists_pointFamily R o r hr (Z.pins t y j)
    simp only [fun u => hG u t y p hp, mF_apply]
    exact mean_twisted B.V_smooth B.V_proj hfV (S := S) (fun m c₀ J hJ => B.V_chern c₀ m J hJ) _ _ _
  obtain ⟨l, hl⟩ := exists_exact Z hf hfc hhc N
  have h6 : cycleInt R (gI W N a Z m q) = (3 : ℂ) ^ R.g * cycleInt R (fun t y =>
      ((expForm m fun i i' => sF Z N t y (tanBasis (q i)) (tanBasis (q i')) : ℝ) : ℂ)) := by
    rw [← stokes_forms (Cl2.sF Z N) hl m q]
    have e1 : cycleInt R (gI W N a Z m q) = ∫ u in Icc (0 : Fin R.g ⊕ Fin R.g → ℝ) 1, cycleInt R (G u) := by
      simp only [← key, cube_const]
    rw [e1, mean_swap B.V_smooth B.V_proj hfV (fun l => Cl.rv Z hf l) (Cl2.mu Z hfc hhc N) q hr hG]
    simp only [hmean]
    simp only [cycleInt, mul_div_assoc, integral_const_mul]
  refine h6.trans ?_
  simp only [sF_tangent]
  rfl

end LaughlinBerry
