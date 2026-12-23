-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.PinBundle
public import LaughlinBerry.ChernWeil
public import LaughlinBerry.Gauge

@[expose] public section

/-!
# The model connection on the ground spaces over a product cycle

The local descriptions of the ground spaces by the bundle `V` carry the projected connection of `V`, and of
the lines of the functions for the pins, to a connection on the bundle of ground spaces. It does not depend on
the choices, and its curvature is the one of `V` at the flux of the reduced line, plus a scalar.

Plan of the proof, in the namespace `PinConn`.

* `Iso`, `form`, `Loc.cwf_form`: an isomorphism `T` between the ranges of two families `V`, `Φ` of projections,
  with the inverse `U`, carries the projected connection of `V` to `Φ d - Φ (dT) U`, and its curvature to
  `T F_V U`. `chernChar_iso` compares the traces.
* `form_conj`: the one-form is covariant under unitaries and under a scalar factor of `T`.
* `connL`, `curv_eq`: the connection form of the line of the functions for a pin.
* `loc_b`, `curv_b`: the isomorphism by the multiplications `B.S`, over the fluxes and the pins.
* `change_b`, `period_b`: the one-form does not depend on the families of functions, and it is periodic.
* `cm_deriv`, `Θg_chart`, `conn_smooth`, `chern_conn`: the pullback to the cycle.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex LaughlinSurface

noncomputable section

namespace LaughlinBerry

variable {R : RefSurface} {A : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}

namespace ProductCycle

variable (Z : ProductCycle R k ι)

/-- The velocity of the pin `j` in the chart `χ`, for a tangent vector of the cycle at `(t, y)`. -/
def pinVel (t : ι → ℝ) (y : {j // Z.free j} → R.X) (j : Fin k) (χ : OpenPartialHomeomorph R.X ℂ)
    (v : Tan ι {j // Z.free j}) : ℂ :=
  if hj : Z.free j then deriv (fun z => χ ((chartAt ℂ (y ⟨j, hj⟩)).symm z)) (chartAt ℂ (y ⟨j, hj⟩) (y ⟨j, hj⟩)) *
    v.2 ⟨j, hj⟩ else fderiv ℝ (fun t' => χ (Z.x j t')) t v.1

/-- The flux of the reduced line in period coordinates, for the functions `p` at the pins. -/
def redFlux {o : R.X} {r : R.X → ℝ} (p : Fin k → PointFamily R o r) (t : ι → ℝ)
    (y : {j // Z.free j} → R.X) : Fin R.g ⊕ Fin R.g → ℝ :=
  Z.c t - ∑ j, (p j).β ((p j).χ (Z.pins t y j))

/-- The derivative of this flux. -/
def redVel {o : R.X} {r : R.X → ℝ} (p : Fin k → PointFamily R o r) (t : ι → ℝ)
    (y : {j // Z.free j} → R.X) (v : Tan ι {j // Z.free j}) : Fin R.g ⊕ Fin R.g → ℝ :=
  fderiv ℝ Z.c t v.1 -
    ∑ j, fderiv ℝ (p j).β ((p j).χ (Z.pins t y j)) (Z.pinVel t y j (p j).χ v)

/-- The curvature of the lines of the pins, with one factor for each electron. -/
def lineTerm {o : R.X} {r : R.X → ℝ} (N : ℕ) (p : Fin k → PointFamily R o r) (t : ι → ℝ)
    (y : {j // Z.free j} → R.X) (u v : Tan ι {j // Z.free j}) : ℂ :=
  N * ∑ j, (p j).curv ((p j).χ (Z.pins t y j)) (Z.pinVel t y j (p j).χ u) (Z.pinVel t y j (p j).χ v)

end ProductCycle

namespace PinConn

/-! ### Isomorphic families of projections -/

section Iso

variable {G F : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- `T` and `U` are inverse to each other between the ranges of `V` and of `Φ`. -/
structure Iso (T : G →L[ℂ] F) (U : F →L[ℂ] G) (V : G →L[ℂ] G) (Φ : F →L[ℂ] F) : Prop where
  TU : ∀ x, T (U x) = Φ x
  UT : ∀ x, U (T x) = V x
  TV : ∀ x, T (V x) = T x
  VU : ∀ x, V (U x) = U x

namespace Iso

variable {T : G →L[ℂ] F} {U : F →L[ℂ] G} {V : G →L[ℂ] G} {Φ : F →L[ℂ] F} (h : Iso T U V Φ)
include h

theorem ΦT (x : G) : Φ (T x) = T x := by rw [← h.TU, h.UT, h.TV]

theorem UΦ (x : F) : U (Φ x) = U x := by rw [← h.TU, h.UT, h.VU]

theorem VV (x : G) : V (V x) = V x := by rw [← h.UT (V x), h.TV, h.UT]

theorem ΦΦ (x : F) : Φ (Φ x) = Φ x := by rw [← h.TU x, h.ΦT]

end Iso

/-- The derivative of a projection vanishes between vectors of the range. -/
theorem idem_deriv {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {P P' : K →L[ℂ] K}
    (h : ∀ x, P (P x) = P x) (h' : ∀ x, P' x = P (P' x) + P' (P x)) (x : K) : P (P' (P x)) = 0 := by
  have h1 := congrArg P (h' (P x))
  rw [map_add, h, h] at h1
  simpa using h1

/-- One half of the curvature of the connection that comes from the projection `V`. -/
theorem half {T Tu Tv : G →L[ℂ] F} {U Uu Uv : F →L[ℂ] G} {V Vu Vv : G →L[ℂ] G} {Φ Φu Φv : F →L[ℂ] F}
    (h : Iso T U V Φ) (hΦu : ∀ x, Φu x = Φ (Φu x) + Φu (Φ x)) 
    (hVv : ∀ x, Vv x = V (Vv x) + Vv (V x)) (hu : ∀ x, Vu x = U (Tu x) + Uu (T x))
    (hv : ∀ x, Vv x = U (Tv x) + Uv (T x)) (kv : ∀ x, Φv x = T (Uv x) + Tv (U x)) (x : F) :
    Φ (Φu (Φv (Φ x))) - Φ (Φu (Tv (U (Φ x)))) + Φ (Tu (Uv (Φ x))) + Φ (Tu (U (Φ (Tv (U x))))) =
      T (V (Vu (Vv (V (U x))))) := by
  have e1 : Φ (Φu (T (Uv (Φ x)))) = 0 := by
    rw [← h.ΦT, idem_deriv h.ΦΦ hΦu]
  have e2 : ∀ z, T (V (Vv (V z))) = 0 := fun z => by rw [idem_deriv h.VV hVv, map_zero]
  have e3 : Uv (Φ x) + U (Tv (U x)) = Vv (V (U x)) := by
    rw [hv, h.TV, h.VU, h.TU, add_comm]
  have e4 : T (Vv (V (U x))) = 0 := by rw [← h.TV, e2]
  rw [kv, h.UΦ, h.UΦ, map_add, map_add, e1, zero_add, sub_self, zero_add, ← map_add, ← map_add, e3]
  rw [← h.TU, h.TV]
  have e5 : U (Tu (Vv (V (U x)))) = Vu (Vv (V (U x))) - Uu (T (Vv (V (U x)))) := by
    rw [hu]; abel
  rw [e5, e4, map_zero, sub_zero]

/-! ### The connection that comes from an isomorphism -/

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The map `X ↦ A X B`. -/
def sand (A : F →L[ℂ] F) (B : F →L[ℂ] G) : (G →L[ℂ] F) →L[ℝ] F →L[ℂ] F :=
  ((ContinuousLinearMap.compL ℂ F F F A) ∘L
    ((ContinuousLinearMap.compL ℂ F G F).flip B)).restrictScalars ℝ

theorem sand_apply (A : F →L[ℂ] F) (B : F →L[ℂ] G) (X : G →L[ℂ] F) (x : F) : sand A B X x = A (X (B x)) := rfl

/-- The one-form `Φ (dT)⁻¹ + c`: the connection `Φ d + form` is the image of the projected connection of `V`
under `T`, plus the scalar `c`. -/
def form (T : W → G →L[ℂ] F) (U : W → F →L[ℂ] G) (Φ : W → F →L[ℂ] F) (c : W → W →L[ℝ] ℂ) (q : W) :
    W →L[ℝ] F →L[ℂ] F :=
  (c q).smulRight (Φ q) - (sand (Φ q) (U q)).comp (fderiv ℝ T q)

theorem form_apply (T : W → G →L[ℂ] F) (U : W → F →L[ℂ] G) (Φ : W → F →L[ℂ] F) (c : W → W →L[ℝ] ℂ) (q u : W) :
    form T U Φ c q u = c q u • Φ q - Φ q ∘L (fderiv ℝ T q u ∘L U q) := rfl

/-- The assumptions near a point. -/
structure Loc (T : W → G →L[ℂ] F) (U : W → F →L[ℂ] G) (V : W → G →L[ℂ] G) (Φ : W → F →L[ℂ] F)
    (c : W → W →L[ℝ] ℂ) (x : W) : Prop where
  iso : ∀ᶠ q in 𝓝 x, Iso (T q) (U q) (V q) (Φ q)
  Ts : ContDiffAt ℝ ∞ T x
  Us : ContDiffAt ℝ ∞ U x
  cs : ContDiffAt ℝ ∞ c x

namespace Loc

variable {T : W → G →L[ℂ] F} {U : W → F →L[ℂ] G} {V : W → G →L[ℂ] G} {Φ : W → F →L[ℂ] F}
    {c : W → W →L[ℝ] ℂ} {x : W} (h : Loc T U V Φ c x)
include h

theorem Φeq : Φ =ᶠ[𝓝 x] fun q => T q ∘L U q := h.iso.mono fun q hq => by ext z; exact (hq.TU z).symm

theorem Veq : V =ᶠ[𝓝 x] fun q => U q ∘L T q := h.iso.mono fun q hq => by ext z; exact (hq.UT z).symm

theorem Φs : ContDiffAt ℝ ∞ Φ x := (ChernWeil.contDiffAt_comp h.Ts h.Us).congr_of_eventuallyEq h.Φeq

theorem Vs : ContDiffAt ℝ ∞ V x := (ChernWeil.contDiffAt_comp h.Us h.Ts).congr_of_eventuallyEq h.Veq

/-- The derivatives of the relations. -/
theorem deriv_rel (u : W) : (∀ z, fderiv ℝ Φ x u z = Φ x (fderiv ℝ Φ x u z) + fderiv ℝ Φ x u (Φ x z)) ∧
    (∀ z, fderiv ℝ V x u z = V x (fderiv ℝ V x u z) + fderiv ℝ V x u (V x z)) ∧
    (∀ z, fderiv ℝ V x u z = U x (fderiv ℝ T x u z) + fderiv ℝ U x u (T x z)) ∧
    ∀ z, fderiv ℝ Φ x u z = T x (fderiv ℝ U x u z) + fderiv ℝ T x u (U x z) := by
  have hT := h.Ts.differentiableAt (by simp)
  have hU := h.Us.differentiableAt (by simp)
  have hΦ := h.Φs.differentiableAt (by simp)
  have hV := h.Vs.differentiableAt (by simp)
  have e1 : Φ =ᶠ[𝓝 x] fun q => Φ q ∘L Φ q := h.iso.mono fun q hq => by ext z; exact (hq.ΦΦ z).symm
  have e2 : V =ᶠ[𝓝 x] fun q => V q ∘L V q := h.iso.mono fun q hq => by ext z; exact (hq.VV z).symm
  refine ⟨fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_⟩
  · have := (ChernWeil.hasFDerivAt_comp hΦ hΦ).2 u
    rw [← e1.fderiv_eq] at this
    exact congrArg (fun L : F →L[ℂ] F => L z) this
  · have := (ChernWeil.hasFDerivAt_comp hV hV).2 u
    rw [← e2.fderiv_eq] at this
    exact congrArg (fun L : G →L[ℂ] G => L z) this
  · have := (ChernWeil.hasFDerivAt_comp hU hT).2 u
    rw [← h.Veq.fderiv_eq] at this
    exact congrArg (fun L : G →L[ℂ] G => L z) this
  · have := (ChernWeil.hasFDerivAt_comp hT hU).2 u
    rw [← h.Φeq.fderiv_eq] at this
    exact congrArg (fun L : F →L[ℂ] F => L z) this

theorem form_smooth_apply (u : W) : ContDiffAt ℝ ∞ (fun q => form T U Φ c q u) x := by
  have h1 : ContDiffAt ℝ ∞ (fun q => fderiv ℝ T q u) x := ChernWeil.smooth_dd h.Ts u
  exact ((h.cs.clm_apply contDiffAt_const).smul h.Φs).sub
    (ChernWeil.contDiffAt_comp h.Φs (ChernWeil.contDiffAt_comp h1 h.Us))

theorem form_smooth [FiniteDimensional ℝ W] : ContDiffAt ℝ ∞ (form T U Φ c) x :=
  contDiffWithinAt_univ.1 (contDiffWithinAt_clm_apply.2 fun u => h.form_smooth_apply u)

/-- The derivative of the one-form. -/
theorem fderiv_form [FiniteDimensional ℝ W] (u v : W) (z : F) : fderiv ℝ (form T U Φ c) x u v z =
    fderiv ℝ c x u v • Φ x z + c x v • fderiv ℝ Φ x u z - (Φ x (fderiv ℝ T x v (fderiv ℝ U x u z)) +
      Φ x (fderiv ℝ (fderiv ℝ T) x u v (U x z)) + fderiv ℝ Φ x u (fderiv ℝ T x v (U x z))) := by
  have hU := h.Us.differentiableAt (by simp)
  have hΦ := h.Φs.differentiableAt (by simp)
  have hc := h.cs.differentiableAt (by simp)
  have hf := h.form_smooth.differentiableAt (by simp)
  have hT' : DifferentiableAt ℝ (fderiv ℝ T) x :=
    (h.Ts.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have e0 : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : W → W →L[ℝ] E}, DifferentiableAt ℝ f x →
      HasFDerivAt (fun q => f q v) ((fderiv ℝ f x).flip v) x := by
    intro E _ _ f hf
    exact (hf.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).congr_fderiv (by ext; simp)
  have hTv := e0 hT'
  have hcv := e0 hc
  have e1 : fderiv ℝ (fun q => form T U Φ c q v) x u = fderiv ℝ (form T U Φ c) x u v := by
    rw [(e0 hf).fderiv]; rfl
  have k1 := ChernWeil.hasFDerivAt_comp hTv.differentiableAt hU
  have k2 := ChernWeil.hasFDerivAt_comp hΦ k1.1
  have k3 := (hcv.smul hΦ.hasFDerivAt).sub k2.1.hasFDerivAt
  have e2 : fderiv ℝ (fun q => form T U Φ c q v) x u = c x v • fderiv ℝ Φ x u + fderiv ℝ c x u v • Φ x -
      fderiv ℝ (fun q => Φ q ∘L (fderiv ℝ T q v ∘L U q)) x u := by
    have := congrArg (fun L : W →L[ℝ] F →L[ℂ] F => L u) k3.fderiv
    exact this
  rw [← e1, e2, k2.2, k1.2, hTv.fderiv]
  simp only [sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, map_add]
  abel

/-- **The curvature of the connection.** -/
theorem cwf_form [FiniteDimensional ℝ W] (u v : W) :
    ChernWeil.cwf (Φ x) (fderiv ℝ Φ x) (form T U Φ c x) (fderiv ℝ (form T U Φ c) x) u v =
      T x ∘L curvature V x u v ∘L U x + (fderiv ℝ c x u v - fderiv ℝ c x v u) • Φ x := by
  have hi := h.iso.self_of_nhds
  obtain ⟨a1, a2, a3, a4⟩ := h.deriv_rel u
  obtain ⟨b1, b2, b3, b4⟩ := h.deriv_rel v
  have hs : fderiv ℝ (fderiv ℝ T) x u v = fderiv ℝ (fderiv ℝ T) x v u := (h.Ts.isSymmSndFDerivAt (by simp)) u v
  ext z
  have H1 := half hi a1 b2 a3 b3 b4 z
  have H2 := half hi b1 a2 b3 a3 a4 z
  have c1 := idem_deriv hi.ΦΦ a1 z
  have c2 := idem_deriv hi.ΦΦ b1 z
  simp only [ChernWeil.cwf, curvature, add_apply, mul_apply_eq_comp,
    sub_apply, ContinuousLinearMap.comp_apply, smul_apply,
    h.fderiv_form, form_apply, map_add, map_sub, map_smul, hi.ΦΦ, hi.UΦ, hs, c1, c2, smul_sub, smul_zero] at H1 H2 ⊢
  rw [← sub_eq_zero]
  rw [← sub_eq_zero] at H1 H2
  linear_combination (norm := module) H1 - H2

end Loc

/-! ### Traces -/

/-- Products of images under the isomorphism. -/
theorem prod_iso {T : G →L[ℂ] F} {U : F →L[ℂ] G} {V : G →L[ℂ] G} {Φ : F →L[ℂ] F} (h : Iso T U V Φ) {m : ℕ}
    (f : Fin m → G →L[ℂ] G) (hf : ∀ i x, V (f i x) = f i x) {x : G} (hx : V x = x) :
    U ((List.ofFn fun i => T ∘L f i ∘L U).prod (T x)) = (List.ofFn f).prod x := by
  induction m with
  | zero => simp [h.UT, hx]
  | succ m ih =>
    rw [ChernWeil.ofFn_prod_succ, ChernWeil.ofFn_prod_succ, mul_apply_eq_comp,
      mul_apply_eq_comp]
    rw [← ih (fun i => f (Fin.succ i)) (fun i => hf (Fin.succ i))]
    simp only [ContinuousLinearMap.comp_apply]
    rw [h.UT, hf]

theorem trOn_iso {T : G →L[ℂ] F} {U : F →L[ℂ] G} {V : G →L[ℂ] G} {Φ : F →L[ℂ] F} (h : Iso T U V Φ)
    (hV : IsStarProjection V) (hΦ : IsStarProjection Φ) {m : ℕ} (f : Fin m → G →L[ℂ] G)
    (hf : ∀ i x, V (f i x) = f i x) : trOn (ChernWeil.rg Φ) (List.ofFn fun i => T ∘L f i ∘L U).prod =
      trOn (ChernWeil.rg V) (List.ofFn f).prod := by
  have k1 : ∀ v : ChernWeil.rg V, V (v : G) = v := fun v => ChernWeil.rg_fixed hV v.2
  have k2 : ∀ v : G, (((ChernWeil.rg V).orthogonalProjectionOnto v : ChernWeil.rg V) : G) = V v :=
    ChernWeil.starProjection_rg hV
  rw [ChernWeil.trOn_frame hV (ChernWeil.frame_one V) (ChernWeil.frame_two hV),
    ChernWeil.trOn_frame hΦ (S := T ∘L (ChernWeil.rg V).subtypeL)
      (S' := (ChernWeil.rg V).orthogonalProjectionOnto ∘L U)]
  · congr 1
    ext v
    change (((ChernWeil.rg V).orthogonalProjectionOnto (U ((List.ofFn fun i => T ∘L f i ∘L U).prod
      (T (v : G)))) : ChernWeil.rg V) : G) =
      ((ChernWeil.rg V).orthogonalProjectionOnto ((List.ofFn f).prod (v : G)) : ChernWeil.rg V)
    rw [prod_iso h f hf (k1 v)]
  · ext v
    change (((ChernWeil.rg V).orthogonalProjectionOnto (U (T (v : G))) : ChernWeil.rg V) : G) = v
    rw [k2, h.UT, h.VV, k1]
  · ext v
    change T (((ChernWeil.rg V).orthogonalProjectionOnto (U v) : ChernWeil.rg V) : G) = Φ v
    rw [k2, h.VU, h.TU]

theorem chernChar_iso {T : G →L[ℂ] F} {U : F →L[ℂ] G} {V : G →L[ℂ] G} {Φ : F →L[ℂ] F} (h : Iso T U V Φ)
    (hV : IsStarProjection V) (hΦ : IsStarProjection Φ) {m : ℕ} (f : Fin m × Fin 2 → Fin m × Fin 2 → G →L[ℂ] G)
    (f' : Fin m × Fin 2 → Fin m × Fin 2 → F →L[ℂ] F) (hf : ∀ q q' x, V (f q q' x) = f q q' x)
    (hf' : ∀ q q', f' q q' = T ∘L f q q' ∘L U) :
    chernChar (ChernWeil.rg Φ) m f' = chernChar (ChernWeil.rg V) m f := by
  rw [chernChar, chernChar]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  rw [← trOn_iso h hV hΦ (fun i => f (σ (i, 0)) (σ (i, 1))) fun i => hf _ _]
  simp only [hf']

end Iso

/-! ### Change of the data -/

section Conj

variable {G F : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {W W' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']

/-- **Covariance of the one-form** under a map `φ` of the parameters, unitaries on both sides, and a scalar
factor `L` of the isomorphism. -/
theorem form_conj {T : W → G →L[ℂ] F} {U : W → F →L[ℂ] G} {V : W → G →L[ℂ] G} {Φ : W → F →L[ℂ] F}
    {c : W → W →L[ℝ] ℂ} {T' : W' → G →L[ℂ] F} {U' : W' → F →L[ℂ] G} {V' : W' → G →L[ℂ] G}
    {Φ' : W' → F →L[ℂ] F} {c' : W' → W' →L[ℝ] ℂ} {φ : W → W'} {D : W →L[ℝ] W'} {x : W}
    (hφ : HasFDerivAt φ D x) (h : Iso (T x) (U x) (V x) (Φ x))
    (h' : Iso (T' (φ x)) (U' (φ x)) (V' (φ x)) (Φ' (φ x))) (hT : DifferentiableAt ℝ T x)
    (hT' : DifferentiableAt ℝ T' (φ x)) (Γ₁ : G ≃ₗᵢ[ℂ] G) (Γ : F ≃ₗᵢ[ℂ] F) {L : W → ℂ} {L' : W →L[ℝ] ℂ}
    (hL : HasFDerivAt L L' x) (hL0 : L x ≠ 0)
    (e1 : ∀ᶠ q in 𝓝 x, ∀ ψ, T' (φ q) (Γ₁ ψ) = L q • Γ (T q ψ)) (e2 : ∀ ψ, V' (φ x) (Γ₁ ψ) = Γ₁ (V x ψ))
    (e3 : ∀ ψ, Φ' (φ x) (Γ ψ) = Γ (Φ x ψ)) (e4 : ∀ w, c' (φ x) (D w) = c x w + L' w / L x) (w : W) (ψ : F) :
    form T' U' Φ' c' (φ x) (D w) (Γ ψ) = Γ (form T U Φ c x w ψ) := by
  let γ₁ : G →L[ℂ] G := (Γ₁.toContinuousLinearEquiv : G →L[ℂ] G)
  let γ : F →L[ℂ] F := (Γ.toContinuousLinearEquiv : F →L[ℂ] F)
  -- the inverse maps
  have k1 : ∀ z, U' (φ x) (Γ z) = (L x)⁻¹ • Γ₁ (U x z) := by
    intro z
    have a1 : Γ (T x (U x z)) = (L x)⁻¹ • T' (φ x) (Γ₁ (U x z)) := by
      rw [e1.self_of_nhds, smul_smul, inv_mul_cancel₀ hL0, one_smul]
    rw [← h'.UΦ, e3, ← h.TU, a1, map_smul, h'.UT, e2, h.VU]
  -- the derivatives
  have k2 : ∀ z, fderiv ℝ T' (φ x) (D w) (Γ₁ z) = L x • Γ (fderiv ℝ T x w z) + L' w • Γ (T x z) := by
    intro z
    have a1 : HasFDerivAt (fun q => T' (φ q)) ((fderiv ℝ T' (φ x)).comp D) x := hT'.hasFDerivAt.comp x hφ
    have a2 := ChernWeil.hasFDerivAt_comp a1.differentiableAt (differentiableAt_const γ₁)
    have a3 := ChernWeil.hasFDerivAt_comp (differentiableAt_const γ) hT
    have a4 := hL.smul a3.1.hasFDerivAt
    have a5 : (fun q => T' (φ q) ∘L γ₁) =ᶠ[𝓝 x] fun q => L q • (γ ∘L T q) :=
      e1.mono fun q hq => by ext ψ; exact hq ψ
    have a6 := congrArg (fun B : W →L[ℝ] G →L[ℂ] F => B w z) a5.fderiv_eq
    simp only [a2.2, a1.fderiv] at a6
    have a7 : fderiv ℝ (fun q => L q • (γ ∘L T q)) x w = L x • fderiv ℝ (fun q => γ ∘L T q) x w +
        L' w • (γ ∘L T x) := congrArg (fun B : W →L[ℝ] G →L[ℂ] F => B w) a4.fderiv
    rw [a7, a3.2] at a6
    simpa [γ, γ₁] using a6
  rw [form_apply, form_apply]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, e3, e4, k1, map_smul, k2, map_sub, smul_add,
    map_add, add_apply, h.TU, h.ΦΦ, smul_smul, inv_mul_cancel₀ hL0, one_smul, div_eq_inv_mul, add_smul]
  abel

end Conj

/-! ### The connection form of the line of a pin -/

section Conn

variable {R : RefSurface} {o : R.X} {r : R.X → ℝ}

theorem measurable_n (hr : IsPoleWeight o r) (p : PointFamily R o r) {ζ : ℂ} (hζ : ζ ∈ p.χ.target) :
    Measurable fun y => p.n ζ y := by
  refine measurable_of_continuousOn_compl_singleton o fun y hy => ContinuousAt.continuousWithinAt ?_
  have hyo : y ≠ o := hy
  have h1 : Continuous r := by
    have h2 : r = fun y => √(r y ^ 2) := funext fun y => by
      refine (Real.sqrt_sq ?_).symm
      by_cases h : y = o
      · rw [h, hr.1]
      · exact (hr.2.1 y h).le
    rw [h2]
    exact Real.continuous_sqrt.comp (SmoothFun.continuous hr.2.2.1)
  have hc : HolChart (chartAt ℂ y) := holChart_chartAt y
  have hs : y ∈ (chartAt ℂ y).source := mem_chart_source ℂ y
  have h3 : ContinuousAt (fun z => p.m ζ ((chartAt ℂ y).symm z)) (chartAt ℂ y y) :=
    (((p.div ζ hζ).1 _ hc y hs hyo).1).continuousAt
  have h4 : ContinuousAt (p.m ζ) y := by
    have h5 := ContinuousAt.comp (f := chartAt ℂ y) h3 ((chartAt ℂ y).continuousAt hs)
    refine h5.congr ?_
    filter_upwards [(chartAt ℂ y).open_source.mem_nhds hs] with z hz
    simp only [Function.comp, (chartAt ℂ y).left_inv hz]
  have h6 : ContinuousAt (fun y => (r y : ℂ) * p.m ζ y) y :=
    (continuous_ofReal.comp h1).continuousAt.mul h4
  refine h6.congr ?_
  filter_upwards [isOpen_ne.mem_nhds hyo] with z hz
  exact (p.n_eq ζ hζ z hz).symm

theorem apply_continuous (y : R.X) : Continuous fun f : Bdd R.X => f y := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun f g => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero (f - g) y

theorem measurable_dn (hr : IsPoleWeight o r) (p : PointFamily R o r) {ζ : ℂ} (hζ : ζ ∈ p.χ.target) (ξ : ℂ) :
    Measurable fun y => (fderiv ℝ p.n ζ ξ : Bdd R.X) y := by
  classical
  have hd : DifferentiableAt ℝ p.n ζ :=
    (p.n_smooth.contDiffAt (p.χ.open_target.mem_nhds hζ)).differentiableAt (by simp)
  have hl : HasDerivAt (fun t : ℝ => ζ + t • ξ) ξ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add ζ
  have h1 : HasDerivAt (fun t : ℝ => p.n (ζ + t • ξ)) (fderiv ℝ p.n ζ ξ) 0 := by
    have h2 : HasFDerivAt p.n (fderiv ℝ p.n ζ) (ζ + (0 : ℝ) • ξ) := by simpa using hd.hasFDerivAt
    exact h2.comp_hasDerivAt 0 hl
  have h3 := hasDerivAt_iff_tendsto_slope_zero.1 h1
  have h4 : ∀ᶠ t : ℝ in 𝓝[≠] 0, ζ + (0 + t) • ξ ∈ p.χ.target := by
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    have h5 : ContinuousAt (fun t : ℝ => ζ + (0 + t) • ξ) 0 := by fun_prop
    exact h5.eventually (p.χ.open_target.mem_nhds (by simpa using hζ))
  let f : ℝ → R.X → ℂ := fun t y => if ζ + (0 + t) • ξ ∈ p.χ.target then
    (t⁻¹ • (p.n (ζ + (0 + t) • ξ) - p.n (ζ + (0 : ℝ) • ξ)) : Bdd R.X) y else 0
  refine measurable_of_tendsto_metrizable' (𝓝[≠] (0 : ℝ)) (f := f) (fun t => ?_) (tendsto_pi_nhds.2 fun y => ?_)
  · by_cases h : ζ + (0 + t) • ξ ∈ p.χ.target
    · simp only [f, ite_eq_left h]
      have h6 : (ζ + (0 : ℝ) • ξ) ∈ p.χ.target := by simpa using hζ
      exact ((measurable_n hr p h).sub (measurable_n hr p h6)).const_smul t⁻¹
    · simp only [f, ite_eq_right h]
      exact measurable_const
  · refine ((apply_continuous y).tendsto _ |>.comp h3).congr' ?_
    filter_upwards [h4] with t ht
    simp only [f, ite_eq_left ht, Function.comp]

theorem integrable_conn (hr : IsPoleWeight o r) (p : PointFamily R o r) {ζ : ℂ} (hζ : ζ ∈ p.χ.target) (ξ : ℂ) :
    Integrable (fun y => conj (p.n ζ y) * (fderiv ℝ p.n ζ ξ : Bdd R.X) y) R.area := by
  refine Integrable.of_bound ((continuous_conj.measurable.comp (measurable_n hr p hζ)).mul
    (measurable_dn hr p hζ ξ)).aestronglyMeasurable (‖p.n ζ‖ * ‖fderiv ℝ p.n ζ ξ‖) (ae_of_all _ fun y => ?_)
  rw [norm_mul, RCLike.norm_conj]
  exact mul_le_mul (lp.norm_apply_le_norm ENNReal.top_ne_zero _ y) (lp.norm_apply_le_norm ENNReal.top_ne_zero _ y)
    (norm_nonneg _) (norm_nonneg _)

theorem lin_int {f g : R.X → ℂ} (hf : Integrable f R.area) (hg : Integrable g R.area) (a b : ℝ) :
    ∫ y, (a • f y + b • g y) ∂R.area = a • (∫ y, f y ∂R.area) + b • ∫ y, g y ∂R.area := by
  refine (integral_add (hf.smul a) (hg.smul b)).trans ?_
  simp only [Pi.smul_apply]
  rw [integral_smul, integral_smul]

/-- The connection form as a linear map. -/
def connL (p : PointFamily R o r) (ζ : ℂ) : ℂ →L[ℝ] ℂ :=
  reCLM.smulRight (p.conn ζ 1) + imCLM.smulRight (p.conn ζ I)

theorem connL_apply (hr : IsPoleWeight o r) (p : PointFamily R o r) {ζ : ℂ} (hζ : ζ ∈ p.χ.target) (ξ : ℂ) :
    connL p ζ ξ = p.conn ζ ξ := by
  have h1 : fderiv ℝ p.n ζ ξ = ξ.re • fderiv ℝ p.n ζ 1 + ξ.im • fderiv ℝ p.n ζ I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  have h2 : (∫ y, conj (p.n ζ y) * (fderiv ℝ p.n ζ ξ : Bdd R.X) y ∂R.area) =
      ξ.re • (∫ y, conj (p.n ζ y) * (fderiv ℝ p.n ζ 1 : Bdd R.X) y ∂R.area) +
        ξ.im • ∫ y, conj (p.n ζ y) * (fderiv ℝ p.n ζ I : Bdd R.X) y ∂R.area := by
    rw [← lin_int (integrable_conn hr p hζ 1) (integrable_conn hr p hζ I)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have h3 : (fderiv ℝ p.n ζ ξ : Bdd R.X) y = ξ.re • (fderiv ℝ p.n ζ 1 : Bdd R.X) y +
        ξ.im • (fderiv ℝ p.n ζ I : Bdd R.X) y := by rw [h1]; rfl
    simp only [h3, real_smul]
    ring
  change ξ.re • p.conn ζ 1 + ξ.im • p.conn ζ I = _
  rw [PointFamily.conn, PointFamily.conn, PointFamily.conn, h2, add_div, real_smul, real_smul, real_smul,
    real_smul, mul_div_assoc, mul_div_assoc]

variable (R) in
/-- The integral of the measurable bounded functions extends to a bounded linear functional. -/
theorem exists_integral : ∃ Λ : Bdd R.X →L[ℂ] ℂ, ∀ f : Bdd R.X, Measurable (fun y => f y) →
    Λ f = ∫ y, f y ∂R.area := by
  have hi : ∀ f : Bdd R.X, Measurable (fun y => f y) → Integrable (fun y => f y) R.area := fun f hf =>
    Integrable.of_bound hf.aestronglyMeasurable ‖f‖
      (ae_of_all _ fun y => lp.norm_apply_le_norm ENNReal.top_ne_zero f y)
  let K : Submodule ℂ (Bdd R.X) :=
    { carrier := {f | Measurable fun y => f y}
      zero_mem' := (measurable_const : Measurable fun _ : R.X => (0 : ℂ))
      add_mem' := fun {f g} hf hg => (Measurable.add hf hg : Measurable fun y => f y + g y)
      smul_mem' := fun c f hf => (Measurable.const_smul hf c : Measurable fun y => c • f y) }
  let I₀ : K →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ y, (f : Bdd R.X) y ∂R.area
      map_add' := fun f g => integral_add (hi f f.2) (hi g g.2)
      map_smul' := fun c f => integral_smul c fun y => (f : Bdd R.X) y }
  obtain ⟨Λ, h, -⟩ := exists_extension_norm_eq K (I₀.mkContinuous (R.area.real univ) fun f => by
    rw [mul_comm]
    exact norm_integral_le_of_norm_le_const
      (ae_of_all _ fun y => lp.norm_apply_le_norm ENNReal.top_ne_zero (f : Bdd R.X) y))
  exact ⟨Λ, fun f hf => h ⟨f, hf⟩⟩

/-- The functions of the family do not vanish in `L²`. -/
theorem norm_n_ne (hr : IsPoleWeight o r) (p : PointFamily R o r) {ζ : ℂ} (hζ : ζ ∈ p.χ.target) :
    (∫ y, ‖p.n ζ y‖ ^ 2 ∂R.area) ≠ 0 := by
  intro h
  have hi : Integrable (fun y => ‖p.n ζ y‖ ^ 2) R.area :=
    Integrable.of_bound ((measurable_n hr p hζ).norm.pow_const 2).aestronglyMeasurable (‖p.n ζ‖ ^ 2)
      (ae_of_all _ fun y => by
        rw [norm_pow, norm_norm]
        exact pow_le_pow_left₀ (norm_nonneg _) (lp.norm_apply_le_norm ENNReal.top_ne_zero _ y) 2)
  have h1 := (integral_eq_zero_iff_of_nonneg (fun y => sq_nonneg ‖p.n ζ y‖) hi).1 h
  have h2 : ∀ x : R.X, ∀ᵐ y ∂R.area, y ≠ x := fun x => by
    rw [ae_iff]
    simpa using Ranks.area_singleton R.isArea x
  have h3 : R.area ≠ 0 := fun h0 => by
    have h4 := R.area_eq
    rw [h0] at h4
    have h5 := Real.pi_pos
    simp at h4
  have := ae_neBot.2 h3
  obtain ⟨y, k1, k2, k3⟩ := (h1.and ((h2 o).and (h2 (p.χ.symm ζ)))).exists
  have k4 : p.n ζ y = 0 := by simpa using k1
  rw [p.n_eq ζ hζ y k2] at k4
  exact mul_ne_zero (ofReal_ne_zero.2 (hr.2.1 y k2).ne')
    ((DivFun.value (p.div ζ hζ) (holChart_chartAt y) (mem_chart_source ℂ y) k2).2 k3) k4

theorem int_sq (f : R.X → ℂ) : ∫ y, conj (f y) * f y ∂R.area = ((∫ y, ‖f y‖ ^ 2 ∂R.area : ℝ) : ℂ) := by
  refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ) (μ := R.area) (f := fun y => ‖f y‖ ^ 2))
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change conj (f y) * f y = ((‖f y‖ ^ 2 : ℝ) : ℂ)
  rw [mul_comm, mul_conj, normSq_eq_norm_sq]

/-- The connection form is smooth. -/
theorem conn_smooth_at (hr : IsPoleWeight o r) (p : PointFamily R o r) {ζ : ℂ} (hζ : ζ ∈ p.χ.target) (ξ : ℂ) :
    ContDiffAt ℝ ∞ (fun z => p.conn z ξ) ζ := by
  obtain ⟨Λ, hΛ⟩ := exists_integral R
  have hU := p.χ.open_target.mem_nhds hζ
  have hn : ContDiffAt ℝ ∞ p.n ζ := p.n_smooth.contDiffAt hU
  have hd : ContDiffAt ℝ ∞ (fun z => fderiv ℝ p.n z ξ) ζ :=
    (hn.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hs : ContDiffAt ℝ ∞ (fun z => star (p.n z)) ζ :=
    ContDiffAt.comp (g := fun f : Bdd R.X => star f) ζ
      (starL' ℝ : Bdd R.X ≃L[ℝ] Bdd R.X).contDiff.contDiffAt hn
  have hL : ContDiff ℝ ∞ Λ := (Λ.restrictScalars ℝ).contDiff
  have h1 : ContDiffAt ℝ ∞ (fun z => Λ (star (p.n z) * fderiv ℝ p.n z ξ)) ζ :=
    hL.contDiffAt.comp ζ (hs.mul hd)
  have h2 : ContDiffAt ℝ ∞ (fun z => Λ (star (p.n z) * p.n z)) ζ := hL.contDiffAt.comp ζ (hs.mul hn)
  have e1 : ∀ z ∈ p.χ.target, Λ (star (p.n z) * fderiv ℝ p.n z ξ) =
      ∫ y, conj (p.n z y) * (fderiv ℝ p.n z ξ : Bdd R.X) y ∂R.area := fun z hz =>
    hΛ _ ((continuous_conj.measurable.comp (measurable_n hr p hz)).mul (measurable_dn hr p hz ξ))
  have e2 : ∀ z ∈ p.χ.target, Λ (star (p.n z) * p.n z) = ((∫ y, ‖p.n z y‖ ^ 2 ∂R.area : ℝ) : ℂ) := by
    intro z hz
    exact (hΛ _ ((continuous_conj.measurable.comp (measurable_n hr p hz)).mul (measurable_n hr p hz))).trans
      (int_sq fun y => p.n z y)
  have h3 : Λ (star (p.n ζ) * p.n ζ) ≠ 0 := by
    rw [e2 ζ hζ]
    exact ofReal_ne_zero.2 (norm_n_ne hr p hζ)
  refine (h1.mul (h2.inv h3)).congr_of_eventuallyEq ?_
  filter_upwards [hU] with z hz
  rw [PointFamily.conn, ← e1 z hz, ← e2 z hz, div_eq_mul_inv]
  rfl

theorem connL_smooth (hr : IsPoleWeight o r) (p : PointFamily R o r) {ζ : ℂ} (hζ : ζ ∈ p.χ.target) :
    ContDiffAt ℝ ∞ (connL p) ζ :=
  (contDiffAt_const.smulRight (conn_smooth_at hr p hζ 1)).add
    (contDiffAt_const.smulRight (conn_smooth_at hr p hζ I))

theorem curv_eq (hr : IsPoleWeight o r) (p : PointFamily R o r) {ζ : ℂ} (hζ : ζ ∈ p.χ.target) (ξ ξ' : ℂ) :
    p.curv ζ ξ ξ' = I / (2 * Real.pi) * (fderiv ℝ (connL p) ζ ξ ξ' - fderiv ℝ (connL p) ζ ξ' ξ) := by
  have hd := (connL_smooth hr p hζ).differentiableAt (by simp)
  have h1 : ∀ ξ ξ' : ℂ, fderiv ℝ (fun z => p.conn z ξ') ζ ξ = fderiv ℝ (connL p) ζ ξ ξ' := by
    intro ξ ξ'
    have h2 : (fun z => p.conn z ξ') =ᶠ[𝓝 ζ] fun z => connL p z ξ' := by
      filter_upwards [p.χ.open_target.mem_nhds hζ] with z hz
      exact (connL_apply hr p hz ξ').symm
    rw [h2.fderiv_eq, fderiv_clm_apply hd (differentiableAt_const ξ')]
    simp
  rw [PointFamily.curv, h1, h1]

end Conn

/-! ### The isomorphism with the bundle of the Laughlin states -/

/-- The operators of `RangeProj` give an isomorphism. -/
theorem iso_proj {G F : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {S : G →L[ℂ] F} {V : G →L[ℂ] G}
    (hV : IsStarProjection V) [FiniteDimensional ℂ (LinearMap.range (V : G →ₗ[ℂ] G))]
    (hS : ∀ ψ, V ψ = ψ → S ψ = 0 → ψ = 0) (K : Submodule ℂ F) [K.HasOrthogonalProjection]
    (hK : ∀ φ, φ ∈ K ↔ ∃ ψ, V ψ = ψ ∧ S ψ = φ) : Iso (S ∘L V)
      (Ring.inverse (RangeProj.gram S V) ∘L ContinuousLinearMap.adjoint (S ∘L V)) V K.starProjection := by
  have hu := RangeProj.isUnit_gram hV hS
  have hVV := RangeProj.V_V hV
  refine ⟨fun x => ?_, fun x => ?_, fun x => congrArg S (hVV x), fun x => ?_⟩
  · rw [RangeProj.proj_eq hV hS K hK]; rfl
  · have h1 : RangeProj.gram S V (V x) = ContinuousLinearMap.adjoint (S ∘L V) (S (V x)) := by
      rw [RangeProj.gram_apply, hVV, sub_self, add_zero]
    change Ring.inverse (RangeProj.gram S V) (ContinuousLinearMap.adjoint (S ∘L V) (S (V x))) = V x
    rw [← h1]
    exact congrArg (fun B : G →L[ℂ] G => B (V x)) (Ring.inverse_mul_cancel _ hu)
  · set u : G := Ring.inverse (RangeProj.gram S V) (ContinuousLinearMap.adjoint (S ∘L V) x) with hudef
    have h1 : RangeProj.gram S V u = ContinuousLinearMap.adjoint (S ∘L V) x :=
      congrArg (fun B : G →L[ℂ] G => B (ContinuousLinearMap.adjoint (S ∘L V) x))
        (Ring.mul_inverse_cancel _ hu)
    have h2 := congrArg V h1
    rw [RangeProj.V_adj hV, ← h1, RangeProj.gram_apply, map_add, map_sub, hVV, sub_self, add_zero,
      RangeProj.V_adj hV] at h2
    change V u = u
    have h3 : u - V u = 0 := by
      have := congrArg (fun z => z - ContinuousLinearMap.adjoint (S ∘L V) (S (V u))) h2
      simpa using this.symm
    exact (sub_eq_zero.1 h3).symm

/-- The chain rule for the curvature. -/
theorem curvature_comp' {F V V' : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] {Φ : V → F →L[ℂ] F}
    {f : V' → V} {f' : V' →L[ℝ] V} {p : V'} (hΦ : DifferentiableAt ℝ Φ (f p)) (hf : HasFDerivAt f f' p)
    (u v : V') : curvature (fun q => Φ (f q)) p u v = curvature Φ (f p) (f' u) (f' v) := by
  have h : HasFDerivAt (fun q => Φ (f q)) ((fderiv ℝ Φ (f p)).comp f') p := hΦ.hasFDerivAt.comp p hf
  simp only [curvature, h.fderiv, ContinuousLinearMap.comp_apply]

section Base

variable {R : RefSurface} {A : ℝ} {k : ℕ} {M : MagLine R A} {F : Type} [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [CompleteSpace F] {W : FockRep M.Space F} {N : ℕ} {a : closedForms R.X} {o : R.X}
  {r : R.X → ℝ}

/-- The fluxes and the coordinates of the pins. -/
abbrev Base (R : RefSurface) (k : ℕ) : Type := (Fin R.g ⊕ Fin R.g → ℝ) × (Fin k → ℂ)

/-- The coordinates in the domains of the families. -/
def dm (p : Fin k → PointFamily R o r) : Set (Base R k) := univ ×ˢ univ.pi fun j => (p j).χ.target

theorem dm_open (p : Fin k → PointFamily R o r) : IsOpen (dm p) :=
  isOpen_univ.prod (isOpen_set_pi finite_univ fun j _ => (p j).χ.open_target)

/-- The flux of the reduced line. -/
def flux (p : Fin k → PointFamily R o r) (x : Base R k) : Fin R.g ⊕ Fin R.g → ℝ :=
  x.1 - ∑ j, (p j).β (x.2 j)

theorem flux_smooth (p : Fin k → PointFamily R o r) {x : Base R k} (hx : x ∈ dm p) :
    ContDiffAt ℝ ∞ (flux p) x := by
  refine contDiffAt_fst.sub (ContDiffAt.sum fun j _ => ?_)
  have h1 : ContDiffAt ℝ ∞ (p j).β (x.2 j) :=
    (p j).β_smooth.contDiffAt ((p j).χ.open_target.mem_nhds (hx.2 j (mem_univ j)))
  exact ContDiffAt.comp (g := (p j).β) x h1 (by fun_prop)

theorem fderiv_flux (p : Fin k → PointFamily R o r) {x : Base R k} (hx : x ∈ dm p) (w : Base R k) :
    fderiv ℝ (flux p) x w = w.1 - ∑ j, fderiv ℝ (p j).β (x.2 j) (w.2 j) := by
  have h1 : ∀ j, HasFDerivAt (fun x : Base R k => (p j).β (x.2 j)) ((fderiv ℝ (p j).β (x.2 j)).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℂ) j).comp
        (ContinuousLinearMap.snd ℝ (Fin R.g ⊕ Fin R.g → ℝ) (Fin k → ℂ)))) x := by
    intro j
    have h2 : DifferentiableAt ℝ (p j).β (x.2 j) :=
      ((p j).β_smooth.contDiffAt ((p j).χ.open_target.mem_nhds (hx.2 j (mem_univ j)))).differentiableAt (by simp)
    exact HasFDerivAt.comp (g := (p j).β) x h2.hasFDerivAt
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℂ) j).comp
        (ContinuousLinearMap.snd ℝ (Fin R.g ⊕ Fin R.g → ℝ) (Fin k → ℂ))).hasFDerivAt
  have h3 := (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).sub (HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => h1 j)
  have h4 := congrArg (fun L : Base R k →L[ℝ] (Fin R.g ⊕ Fin R.g → ℝ) => L w) h3.fderiv
  refine Eq.trans ?_ (h4.trans ?_)
  · rfl
  · simp

variable (B : PinBundle M W N k a o r)

/-- The projections to the Laughlin states at the flux of the reduced line. -/
def Vb (p : Fin k → PointFamily R o r) (x : Base R k) : B.F₁ →L[ℂ] B.F₁ := B.V (flux p x)

/-- The multiplication on the Laughlin states. -/
def Tb (p : Fin k → PointFamily R o r) (x : Base R k) : B.F₁ →L[ℂ] F := B.S p x.2 ∘L Vb B p x

/-- Its inverse on the ground space. -/
def Ub (p : Fin k → PointFamily R o r) (x : Base R k) : F →L[ℂ] B.F₁ :=
  Ring.inverse (RangeProj.gram (B.S p x.2) (Vb B p x)) ∘L ContinuousLinearMap.adjoint (Tb B p x)

variable (M W N a) in
/-- The ground projections. -/
def Pb (p : Fin k → PointFamily R o r) (x : Base R k) : F →L[ℂ] F :=
  M.P W (a + ∑ l, x.1 l • R.basis.e l) (divisor fun j => (p j).χ.symm (x.2 j)) N

/-- The connection form of the lines of the pins, once for each electron. -/
def cb (N : ℕ) (p : Fin k → PointFamily R o r) (x : Base R k) : Base R k →L[ℝ] ℂ :=
  (N : ℂ) • ∑ j, (connL (p j) (x.2 j)).comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℂ) j).comp
    (ContinuousLinearMap.snd ℝ (Fin R.g ⊕ Fin R.g → ℝ) (Fin k → ℂ)))

theorem cb_apply (N : ℕ) (p : Fin k → PointFamily R o r) (x w : Base R k) :
    cb N p x w = N * ∑ j, connL (p j) (x.2 j) (w.2 j) := by
  simp [cb]

theorem cb_smooth (hr : IsPoleWeight o r) {p : Fin k → PointFamily R o r} {x : Base R k} (hx : x ∈ dm p) :
    ContDiffAt ℝ ∞ (cb N p) x := by
  refine ContDiffAt.const_smul (N : ℂ) (ContDiffAt.sum fun j _ => ContDiffAt.clm_comp ?_ contDiffAt_const)
  exact ContDiffAt.comp (g := connL (p j)) (f := fun x : Base R k => x.2 j) x
    (connL_smooth hr (p j) (hx.2 j (mem_univ j))) (by fun_prop)

theorem finite_V (c : Fin R.g ⊕ Fin R.g → ℝ) :
    FiniteDimensional ℂ (LinearMap.range (B.V c : B.F₁ →ₗ[ℂ] B.F₁)) :=
  Module.finite_of_finrank_pos (by rw [B.V_rank]; positivity)

theorem inj_S {p : Fin k → PointFamily R o r} {x : Base R k} (hx : x ∈ dm p) (ψ : B.F₁)
    (h : Vb B p x ψ = ψ) (h' : B.S p x.2 ψ = 0) : ψ = 0 :=
  (B.S_maps p x.2 (fun j => hx.2 j (mem_univ j)) x.1 ψ h).1 h'

/-- The ground space is the image of the Laughlin states. -/
theorem mem_ground {p : Fin k → PointFamily R o r} {x : Base R k} (hx : x ∈ dm p) (φ : F) :
    φ ∈ (M.ground W (a + ∑ l, x.1 l • R.basis.e l) (divisor fun j => (p j).χ.symm (x.2 j)) N).topologicalClosure ↔
      ∃ ψ, Vb B p x ψ = ψ ∧ B.S p x.2 ψ = φ := by
  set K := M.ground W (a + ∑ l, x.1 l • R.basis.e l) (divisor fun j => (p j).χ.symm (x.2 j)) N with hK
  have hz : ∀ j, x.2 j ∈ (p j).χ.target := fun j => hx.2 j (mem_univ j)
  have hmem : ∀ φ, φ ∈ K ↔ ∃ ψ, Vb B p x ψ = ψ ∧ B.S p x.2 ψ = φ := fun φ =>
    ⟨B.S_onto p x.2 hz x.1 φ, by rintro ⟨ψ, h, rfl⟩; exact (B.S_maps p x.2 hz x.1 ψ h).2⟩
  have := finite_V B (flux p x)
  have hKf : FiniteDimensional ℂ K := by
    have h8 : K ≤ (LinearMap.range (B.V (flux p x) : B.F₁ →ₗ[ℂ] B.F₁)).map (B.S p x.2 : B.F₁ →ₗ[ℂ] F) := by
      intro φ hφ
      obtain ⟨ψ, h, rfl⟩ := (hmem φ).1 hφ
      exact ⟨ψ, ⟨ψ, h⟩, rfl⟩
    exact Submodule.finiteDimensional_of_le h8
  rw [(Submodule.closed_of_finiteDimensional K).submodule_topologicalClosure_eq]
  exact hmem φ

theorem iso_b {p : Fin k → PointFamily R o r} {x : Base R k} (hx : x ∈ dm p) :
    Iso (Tb B p x) (Ub B p x) (Vb B p x) (Pb M W N a p x) := by
  have := finite_V B (flux p x)
  exact iso_proj (B.V_proj _) (inj_S B hx) _ (mem_ground B hx)

theorem Vb_smooth {p : Fin k → PointFamily R o r} {x : Base R k} (hx : x ∈ dm p) : ContDiffAt ℝ ∞ (Vb B p) x :=
  B.V_smooth.contDiffAt.comp x (flux_smooth p hx)

theorem Sb_smooth {p : Fin k → PointFamily R o r} {x : Base R k} (hx : x ∈ dm p) :
    ContDiffAt ℝ ∞ (fun x : Base R k => B.S p x.2) x :=
  ((B.S_smooth p).contDiffAt ((isOpen_set_pi finite_univ fun j _ => (p j).χ.open_target).mem_nhds hx.2)).comp x
    contDiffAt_snd

/-- The data near a point. -/
theorem loc_b (hr : IsPoleWeight o r) {p : Fin k → PointFamily R o r} {x : Base R k} (hx : x ∈ dm p) :
    Loc (Tb B p) (Ub B p) (Vb B p) (Pb M W N a p) (cb N p) x := by
  have hS := Sb_smooth B hx
  have hV := Vb_smooth B hx
  have h1 : ContDiffAt ℝ ∞ (Tb B p) x := RangeProj.contDiffAt_comp hS hV
  have h2 : ContDiffAt ℝ ∞ (fun y => ContinuousLinearMap.adjoint (Tb B p y)) x :=
    ContDiffAt.comp (g := RangeProj.adjR) x (ContinuousLinearMap.contDiff _).contDiffAt h1
  have h3 : ContDiffAt ℝ ∞ (fun y => RangeProj.gram (B.S p y.2) (Vb B p y)) x :=
    (RangeProj.contDiffAt_comp h2 h1).add (contDiffAt_const.sub hV)
  have := finite_V B (flux p x)
  obtain ⟨u, hu⟩ := RangeProj.isUnit_gram (B.V_proj (flux p x)) (inj_S B hx)
  have h4 : ContDiffAt ℝ ∞ (Ring.inverse : (B.F₁ →L[ℂ] B.F₁) → B.F₁ →L[ℂ] B.F₁)
      (RangeProj.gram (B.S p x.2) (Vb B p x)) := by
    change ContDiffAt ℝ ∞ _ (RangeProj.gram (B.S p x.2) (B.V (flux p x)))
    exact hu ▸ contDiffAt_ringInverse ℝ u
  have h5 : ContDiffAt ℝ ∞ (fun y => Ring.inverse (RangeProj.gram (B.S p y.2) (Vb B p y))) x :=
    ContDiffAt.comp (g := Ring.inverse) x h4 h3
  refine ⟨?_, h1, RangeProj.contDiffAt_comp h5 h2, ?_⟩
  · filter_upwards [(dm_open p).mem_nhds hx] with y hy using iso_b B hy
  · exact cb_smooth hr hx

/-- The connection in the coordinates of the base. -/
def Θb (p : Fin k → PointFamily R o r) : Base R k → Base R k →L[ℝ] F →L[ℂ] F :=
  form (Tb B p) (Ub B p) (Pb M W N a p) (cb N p)

theorem fderiv_cb (hr : IsPoleWeight o r) {p : Fin k → PointFamily R o r} {x : Base R k} (hx : x ∈ dm p)
    (u v : Base R k) : fderiv ℝ (cb N p) x u v = N * ∑ j, fderiv ℝ (connL (p j)) (x.2 j) (u.2 j) (v.2 j) := by
  have hc : DifferentiableAt ℝ (cb N p) x := (cb_smooth hr hx).differentiableAt (by simp)
  have h0 : HasFDerivAt (fun q => cb N p q v) ((fderiv ℝ (cb N p) x).flip v) x :=
    (hc.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).congr_fderiv (ContinuousLinearMap.ext fun w => by simp)
  let P : Fin k → Base R k →L[ℝ] ℂ := fun j => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℂ) j).comp
    (ContinuousLinearMap.snd ℝ (Fin R.g ⊕ Fin R.g → ℝ) (Fin k → ℂ))
  have h1 : ∀ j, HasFDerivAt (fun q : Base R k => connL (p j) (q.2 j) (v.2 j))
      (((fderiv ℝ (connL (p j)) (x.2 j)).comp (P j)).flip (v.2 j)) x := by
    intro j
    have h2 := ((connL_smooth hr (p j) (hx.2 j (mem_univ j))).differentiableAt (by simp)).hasFDerivAt
    have h3 : HasFDerivAt (fun q : Base R k => connL (p j) (q.2 j)) ((fderiv ℝ (connL (p j)) (x.2 j)).comp (P j)) x :=
      HasFDerivAt.comp (g := connL (p j)) (f := fun q : Base R k => q.2 j) x h2 (P j).hasFDerivAt
    exact (h3.clm_apply (hasFDerivAt_const (v.2 j) x)).congr_fderiv (ContinuousLinearMap.ext fun w => by simp)
  have h4 := (HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => h1 j).const_mul (N : ℂ)
  have h5 : (fun q => cb N p q v) = fun q => (N : ℂ) * ∑ j, connL (p j) (q.2 j) (v.2 j) :=
    funext fun q => cb_apply N p q v
  rw [h5] at h0
  have h6 := congrArg (fun L : Base R k →L[ℝ] ℂ => L u) (h0.unique h4)
  simpa [P] using h6

/-- **The curvature in the coordinates of the base.** -/
theorem curv_b (hr : IsPoleWeight o r) {p : Fin k → PointFamily R o r} {x : Base R k} (hx : x ∈ dm p)
    (u v : Base R k) : (I / (2 * Real.pi)) • ChernWeil.cwf (Pb M W N a p x) (fderiv ℝ (Pb M W N a p) x) (Θb B p x)
      (fderiv ℝ (Θb B p) x) u v = Tb B p x ∘L (chern B.V (flux p x) (fderiv ℝ (flux p) x u) (fderiv ℝ (flux p) x v) +
        (N * ∑ j, (p j).curv (x.2 j) (u.2 j) (v.2 j)) • B.V (flux p x)) ∘L Ub B p x := by
  have hl := loc_b B hr hx
  have hi := iso_b B hx
  have h1 : curvature (Vb B p) x u v = curvature B.V (flux p x) (fderiv ℝ (flux p) x u) (fderiv ℝ (flux p) x v) :=
    curvature_comp' (B.V_smooth.differentiable (by simp) _)
      ((flux_smooth p hx).differentiableAt (by simp)).hasFDerivAt u v
  have h2 : (N * ∑ j, (p j).curv (x.2 j) (u.2 j) (v.2 j) : ℂ) =
      I / (2 * Real.pi) * (fderiv ℝ (cb N p) x u v - fderiv ℝ (cb N p) x v u) := by
    rw [fderiv_cb hr hx, fderiv_cb hr hx, ← mul_sub, ← Finset.sum_sub_distrib, mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => curv_eq hr (p j) (hx.2 j (mem_univ j)) _ _
  rw [Θb, hl.cwf_form, h1, h2, chern]
  ext ψ
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, map_add, map_smul, smul_add, smul_smul]
  congr 2
  change _ = Tb B p x (Vb B p x (Ub B p x ψ))
  rw [hi.VU, hi.TU]

end Base

section Change

variable {R : RefSurface} {A : ℝ} {k : ℕ} {M : MagLine R A} {F : Type} [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [CompleteSpace F] {W : FockRep M.Space F} {N : ℕ} {a : closedForms R.X} {o : R.X}
  {r : R.X → ℝ}

/-- The logarithmic derivative of a power of a product. -/
theorem exists_log {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {J : Type} [Fintype J] (N : ℕ)
    {f : J → E → ℂ} {x : E} (h0 : ∀ j, f j x ≠ 0) (hf : ∀ j, DifferentiableAt ℝ (f j) x) :
    ∃ L' : E →L[ℝ] ℂ, HasFDerivAt (fun q => (∏ j, f j q) ^ N) L' x ∧
      ∀ w, L' w / (∏ j, f j x) ^ N = N * ∑ j, fderiv ℝ (f j) x w / f j x := by
  classical
  have h1 := (HasFDerivAt.finsetProd fun j (_ : j ∈ Finset.univ) => (hf j).hasFDerivAt).pow N
  refine ⟨_, h1, fun w => ?_⟩
  have h2 : ∏ j, f j x ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => h0 j
  have h3 : ∀ j, (∏ i ∈ Finset.univ.erase j, f i x) = (∏ i, f i x) / f j x := fun j => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), mul_div_cancel_left₀ _ (h0 j)]
  rcases N with _ | N
  · simp
  simp only [smul_apply, sum_apply, h3, smul_eq_mul, Nat.add_sub_cancel]
  rw [div_eq_iff (pow_ne_zero _ h2), Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [nsmul_eq_mul, pow_succ]
  ring

/-- The change of the coordinates of the pins between two choices of the families. -/
def tau (p p' : Fin k → PointFamily R o r) (x : Base R k) : Base R k :=
  (x.1, fun j => (p' j).χ ((p j).χ.symm (x.2 j)))

/-- Its derivative. -/
def dtau (p p' : Fin k → PointFamily R o r) (x : Base R k) : Base R k →L[ℝ] Base R k :=
  (ContinuousLinearMap.fst ℝ (Fin R.g ⊕ Fin R.g → ℝ) (Fin k → ℂ)).prod (ContinuousLinearMap.pi fun j =>
    ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (fun z => (p' j).χ ((p j).χ.symm z)) (x.2 j))).restrictScalars
      ℝ).comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℂ) j).comp
        (ContinuousLinearMap.snd ℝ (Fin R.g ⊕ Fin R.g → ℝ) (Fin k → ℂ))))

theorem dtau_apply (p p' : Fin k → PointFamily R o r) (x w : Base R k) : dtau p p' x w =
    (w.1, fun j => deriv (fun z => (p' j).χ ((p j).χ.symm z)) (x.2 j) * w.2 j) := by
  refine Prod.ext rfl (funext fun j => ?_)
  change w.2 j • deriv (fun z => (p' j).χ ((p j).χ.symm z)) (x.2 j) = _
  rw [smul_eq_mul, mul_comm]

theorem analytic_trans {c c' : OpenPartialHomeomorph R.X ℂ} (hc : HolChart c) (hc' : HolChart c') {z : ℂ}
    (hz : z ∈ c.target) (hz' : c.symm z ∈ c'.source) : AnalyticAt ℂ (fun z => c' (c.symm z)) z := by
  have h1 := trans_analyticAt hc hc' (c.map_target hz) hz'
  rwa [c.right_inv hz] at h1

theorem hasFDerivAt_tau {p p' : Fin k → PointFamily R o r} {x : Base R k} (hx : x ∈ dm p)
    (hx' : ∀ j, (p j).χ.symm (x.2 j) ∈ (p' j).χ.source) : HasFDerivAt (tau p p') (dtau p p' x) x := by
  refine (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).prodMk (hasFDerivAt_pi.2 fun j => ?_)
  exact HasFDerivAt.comp (g := fun z => (p' j).χ ((p j).χ.symm z)) (f := fun x : Base R k => x.2 j) x
    ((analytic_trans (p j).hol (p' j).hol (hx.2 j (mem_univ j)) (hx' j)).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℂ) j).comp
      (ContinuousLinearMap.snd ℝ (Fin R.g ⊕ Fin R.g → ℝ) (Fin k → ℂ))).hasFDerivAt

variable (B : PinBundle M W N k a o r)

/-- **The one-form does not depend on the choice of the families.** -/
theorem change_b (hr : IsPoleWeight o r) {p p' : Fin k → PointFamily R o r} {x : Base R k} (hx : x ∈ dm p)
    (hx' : ∀ j, (p j).χ.symm (x.2 j) ∈ (p' j).χ.source) (w : Base R k) :
    Θb B p' (tau p p' x) (dtau p p' x w) = Θb B p x w := by
  have hz : ∀ j, x.2 j ∈ (p j).χ.target := fun j => hx.2 j (mem_univ j)
  have hy : tau p p' x ∈ dm p' := ⟨mem_univ _, fun j _ => (p' j).χ.map_source (hx' j)⟩
  obtain ⟨Γ, lam, hlam, hev⟩ := B.change p p' x.2 hz hx'
  let f : Fin k → Base R k → ℂ := fun j q => lam j (q.2 j)
  have hf : ∀ j, HasFDerivAt (f j) ((fderiv ℝ (lam j) (x.2 j)).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℂ) j).comp
        (ContinuousLinearMap.snd ℝ (Fin R.g ⊕ Fin R.g → ℝ) (Fin k → ℂ)))) x := fun j =>
    HasFDerivAt.comp (g := lam j) (f := fun q : Base R k => q.2 j) x
      ((hlam j).2.differentiableAt (by simp)).hasFDerivAt
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℂ) j).comp
        (ContinuousLinearMap.snd ℝ (Fin R.g ⊕ Fin R.g → ℝ) (Fin k → ℂ))).hasFDerivAt
  obtain ⟨L', hL', hLw⟩ := exists_log N (f := f) (x := x) (fun j => (hlam j).1) fun j => (hf j).differentiableAt
  have hL0 : (∏ j, f j x) ^ N ≠ 0 := pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun j _ => (hlam j).1)
  have hev' : ∀ᶠ q : Base R k in 𝓝 x, _ := (continuous_snd.continuousAt (x := x)).eventually hev
  have hP : Pb M W N a p' (tau p p' x) = Pb M W N a p x := by
    have h1 : (fun j => (p' j).χ.symm ((tau p p' x).2 j)) = fun j => (p j).χ.symm (x.2 j) :=
      funext fun j => (p' j).χ.left_inv (hx' j)
    rw [Pb, h1]
    rfl
  have hs := (loc_b B hr hx)
  have hs' := (loc_b B hr hy)
  ext ψ
  refine form_conj (V := Vb B p) (V' := Vb B p') (φ := tau p p') (D := dtau p p' x) (hasFDerivAt_tau hx hx')
    (iso_b B hx) (iso_b B hy) (hs.Ts.differentiableAt (by simp)) (hs'.Ts.differentiableAt (by simp)) Γ
    (LinearIsometryEquiv.refl ℂ F) hL' hL0 ?_ ?_ (fun ψ => ?_) (fun w => ?_) w ψ
  · filter_upwards [hev'] with q hq ψ
    obtain ⟨h1, h2, -⟩ := hq
    change B.S p' (tau p p' q).2 (B.V (flux p' (tau p p' q)) (Γ ψ)) = (∏ j, f j q) ^ N • B.S p q.2 (B.V (flux p q) ψ)
    rw [← h1]
    exact congrArg _ (h2 q.1 ψ)
  · exact hev.self_of_nhds.2.1 x.1
  · rw [hP]; rfl
  · rw [hLw, cb_apply, cb_apply, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have h3 := hev.self_of_nhds.2.2 j (w.2 j)
    rw [connL_apply hr (p j) (hz j), connL_apply hr (p' j) (hy.2 j (mem_univ j)), (hf j).fderiv, dtau_apply]
    exact h3

/-- **Periods of the flux** act by unitaries. -/
theorem period_b (hr : IsPoleWeight o r) (n : Fin R.g ⊕ Fin R.g → ℝ) {G : R.X → ℂ}
    (hG : IsGauge (∑ l, n l • R.basis.e l) G) : ∃ Γ : F ≃ₗᵢ[ℂ] F,
      (∀ (c : Fin R.g ⊕ Fin R.g → ℝ) (D : R.X →₀ ℕ) ψ, M.P W (a + ∑ l, (c + n) l • R.basis.e l) D N (Γ ψ) =
        Γ (M.P W (a + ∑ l, c l • R.basis.e l) D N ψ)) ∧
      ∀ (p : Fin k → PointFamily R o r) (x : Base R k), x ∈ dm p → ∀ w ψ,
        Θb B p (x.1 + n, x.2) w (Γ ψ) = Γ (Θb B p x w ψ) := by
  obtain ⟨Γ₁, Γ, h1, h2, h3⟩ := B.gauge n G hG
  refine ⟨Γ, h3, fun p x hx w ψ => ?_⟩
  have hy : ((x.1 + n, x.2) : Base R k) ∈ dm p := ⟨mem_univ _, hx.2⟩
  have hφ : HasFDerivAt (fun q : Base R k => ((q.1 + n, q.2) : Base R k)) (ContinuousLinearMap.id ℝ (Base R k)) x :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).add_const n).prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := x))
  have hV : ∀ (q : Base R k) ψ, Vb B p (q.1 + n, q.2) (Γ₁ ψ) = Γ₁ (Vb B p q ψ) := by
    intro q ψ
    have h4 : flux p (q.1 + n, q.2) = flux p q + n := by
      simp only [flux]
      abel
    rw [Vb, h4, h1]
    rfl
  exact form_conj (V := Vb B p) (V' := Vb B p) (φ := fun q : Base R k => ((q.1 + n, q.2) : Base R k))
    (D := ContinuousLinearMap.id ℝ (Base R k)) hφ
    (iso_b B hx) (iso_b B hy) ((loc_b B hr hx).Ts.differentiableAt (by simp))
    ((loc_b B hr hy).Ts.differentiableAt (by simp)) Γ₁ Γ (L := fun _ => 1) (L' := 0) (hasFDerivAt_const _ _)
    one_ne_zero (Filter.Eventually.of_forall fun q ψ => by
      change B.S p q.2 (Vb B p (q.1 + n, q.2) (Γ₁ ψ)) = (1 : ℂ) • Γ (B.S p q.2 (Vb B p q ψ))
      rw [hV, h2, one_smul]) (hV x) (fun ψ => h3 x.1 _ ψ) (fun w => by
      rw [cb_apply, cb_apply]; simp) w ψ

end Change

/-! ### The pullback to the cycle -/

section Cycle

open ChernWeil (pt tg src ch)

variable {R : RefSurface} {A : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} {M : MagLine R A} {F : Type}
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {W : FockRep M.Space F} {N : ℕ}
  {a : closedForms R.X} {o : R.X} {r : R.X → ℝ} (Z : ProductCycle R k ι)

/-- The paths of the pins are smooth in charts. -/
theorem path_smooth (j : Fin k) {t : ι → ℝ} {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ)
    (h : Z.x j t ∈ χ.source) : ContDiffAt ℝ ∞ (fun t' => χ (Z.x j t')) t := by
  obtain ⟨h1, h2⟩ := contMDiffAt_iff_target.1 (Z.x_smooth j t)
  have h3 : ContDiffAt ℝ ∞ (fun t' => chartAt ℂ (Z.x j t) (Z.x j t')) t := by
    have h4 := contMDiffAt_iff_contDiffAt.1 h2
    simpa [extChartAt, Function.comp_def] using h4
  have hs := mem_chart_source ℂ (Z.x j t)
  have h5 := ((trans_analyticAt (holChart_chartAt (Z.x j t)) hχ hs h).contDiffAt (n := ∞)).restrict_scalars ℝ
  refine (ContDiffAt.comp (g := fun z => χ ((chartAt ℂ (Z.x j t)).symm z)) t h5 h3).congr_of_eventuallyEq ?_
  filter_upwards [h1.eventually ((chartAt ℂ (Z.x j t)).open_source.mem_nhds hs)] with t' ht'
  simp only [Function.comp, (chartAt ℂ (Z.x j t)).left_inv ht']

theorem pins_free (t : ι → ℝ) (y : {j // Z.free j} → R.X) {j : Fin k} (hj : Z.free j) :
    Z.pins t y j = y ⟨j, hj⟩ := dite_eq_left hj

theorem pins_fixed (t : ι → ℝ) (y : {j // Z.free j} → R.X) {j : Fin k} (hj : ¬Z.free j) :
    Z.pins t y j = Z.x j t := dite_eq_right hj

theorem pinVel_free (t : ι → ℝ) (y : {j // Z.free j} → R.X) {j : Fin k} (hj : Z.free j)
    (χ : OpenPartialHomeomorph R.X ℂ) (v : Tan ι {j // Z.free j}) : Z.pinVel t y j χ v =
      deriv (fun z => χ ((chartAt ℂ (y ⟨j, hj⟩)).symm z)) (chartAt ℂ (y ⟨j, hj⟩) (y ⟨j, hj⟩)) * v.2 ⟨j, hj⟩ :=
  dite_eq_left hj

theorem pinVel_fixed (t : ι → ℝ) (y : {j // Z.free j} → R.X) {j : Fin k} (hj : ¬Z.free j)
    (χ : OpenPartialHomeomorph R.X ℂ) (v : Tan ι {j // Z.free j}) : Z.pinVel t y j χ v =
      fderiv ℝ (fun t' => χ (Z.x j t')) t v.1 := dite_eq_right hj

/-- The velocity of a pin as a linear map. -/
def pinVelL (t : ι → ℝ) (y : {j // Z.free j} → R.X) (j : Fin k) (χ : OpenPartialHomeomorph R.X ℂ) :
    Tan ι {j // Z.free j} →L[ℝ] ℂ :=
  if hj : Z.free j then
    ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (fun z => χ ((chartAt ℂ (y ⟨j, hj⟩)).symm z))
      (chartAt ℂ (y ⟨j, hj⟩) (y ⟨j, hj⟩)))).restrictScalars ℝ).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : {j // Z.free j} => ℂ) ⟨j, hj⟩).comp
        (ContinuousLinearMap.snd ℝ (ι → ℝ) ({j // Z.free j} → ℂ)))
  else (fderiv ℝ (fun t' => χ (Z.x j t')) t).comp (ContinuousLinearMap.fst ℝ (ι → ℝ) ({j // Z.free j} → ℂ))

theorem pinVelL_apply (t : ι → ℝ) (y : {j // Z.free j} → R.X) (j : Fin k) (χ : OpenPartialHomeomorph R.X ℂ)
    (v : Tan ι {j // Z.free j}) : pinVelL Z t y j χ v = Z.pinVel t y j χ v := by
  by_cases hj : Z.free j
  · rw [pinVelL, dite_eq_left hj, pinVel_free Z t y hj]
    change v.2 ⟨j, hj⟩ • (_ : ℂ) = _
    rw [smul_eq_mul, mul_comm]
  · rw [pinVelL, dite_eq_right hj, pinVel_fixed Z t y hj]
    rfl

/-- The velocity of a pin in two charts. -/
theorem pinVel_change (t : ι → ℝ) (y : {j // Z.free j} → R.X) (j : Fin k) {χ χ' : OpenPartialHomeomorph R.X ℂ}
    (hχ : HolChart χ) (hχ' : HolChart χ') (h : Z.pins t y j ∈ χ.source) (h' : Z.pins t y j ∈ χ'.source)
    (v : Tan ι {j // Z.free j}) : Z.pinVel t y j χ' v =
      deriv (fun z => χ' (χ.symm z)) (χ (Z.pins t y j)) * Z.pinVel t y j χ v := by
  by_cases hj : Z.free j
  · rw [pins_free Z t y hj] at h h' ⊢
    rw [pinVel_free Z t y hj, pinVel_free Z t y hj, ← mul_assoc,
      ChernWeil.deriv_charts (holChart_chartAt _) hχ hχ' (mem_chart_source ℂ _) h h']
  · rw [pins_fixed Z t y hj] at h h' ⊢
    rw [pinVel_fixed Z t y hj, pinVel_fixed Z t y hj]
    have h1 := ((path_smooth Z j hχ h).differentiableAt (by simp)).hasFDerivAt
    have h2 := (trans_analyticAt hχ hχ' h h').differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have h3 := HasFDerivAt.comp (g := fun z => χ' (χ.symm z)) (f := fun t' => χ (Z.x j t')) t h2 h1
    have h4 : (fun t' => χ' (Z.x j t')) =ᶠ[𝓝 t] (fun z => χ' (χ.symm z)) ∘ fun t' => χ (Z.x j t') := by
      filter_upwards [(Z.x_smooth j).continuous.continuousAt.eventually (χ.open_source.mem_nhds h)] with t' ht'
      simp only [Function.comp, χ.left_inv ht']
    rw [h4.fderiv_eq, h3.fderiv]
    change fderiv ℝ (fun t' => χ (Z.x j t')) t v.1 • (_ : ℂ) = _
    rw [smul_eq_mul, mul_comm]

/-- The point of the base for the parameters `t`, `y`. -/
def bp (p : Fin k → PointFamily R o r) (t : ι → ℝ) (y : {j // Z.free j} → R.X) : Base R k :=
  (Z.c t, fun j => (p j).χ (Z.pins t y j))

/-- Its velocity. -/
def vel (p : Fin k → PointFamily R o r) (t : ι → ℝ) (y : {j // Z.free j} → R.X) :
    Tan ι {j // Z.free j} →L[ℝ] Base R k :=
  ((fderiv ℝ Z.c t).comp (ContinuousLinearMap.fst ℝ (ι → ℝ) ({j // Z.free j} → ℂ))).prod
    (ContinuousLinearMap.pi fun j => pinVelL Z t y j (p j).χ)

theorem vel_apply (p : Fin k → PointFamily R o r) (t : ι → ℝ) (y : {j // Z.free j} → R.X)
    (v : Tan ι {j // Z.free j}) : vel Z p t y v = (fderiv ℝ Z.c t v.1, fun j => Z.pinVel t y j (p j).χ v) :=
  Prod.ext rfl (funext fun j => pinVelL_apply Z t y j (p j).χ v)

theorem bp_mem {p : Fin k → PointFamily R o r} {t : ι → ℝ} {y : {j // Z.free j} → R.X}
    (hp : ∀ j, Z.pins t y j ∈ (p j).χ.source) : bp Z p t y ∈ dm p :=
  ⟨mem_univ _, fun j _ => (p j).χ.map_source (hp j)⟩

variable (M W N a) in
/-- The ground projections over the cycle. -/
def Φg (t : ι → ℝ) (y : {j // Z.free j} → R.X) : F →L[ℂ] F :=
  M.P W (a + ∑ l, Z.c t l • R.basis.e l) (divisor (Z.pins t y)) N

theorem Pb_bp {p : Fin k → PointFamily R o r} {t : ι → ℝ} {y : {j // Z.free j} → R.X}
    (hp : ∀ j, Z.pins t y j ∈ (p j).χ.source) : Pb M W N a p (bp Z p t y) = Φg M W N a Z t y := by
  have h1 : (fun j => (p j).χ.symm ((bp Z p t y).2 j)) = Z.pins t y := funext fun j => (p j).χ.left_inv (hp j)
  rw [Pb, h1]
  rfl

variable (B : PinBundle M W N k a o r)

/-- The one-form on the cycle, for one choice of the families. -/
def Θg (p : Fin k → PointFamily R o r) (t : ι → ℝ) (y : {j // Z.free j} → R.X) :
    Tan ι {j // Z.free j} →L[ℝ] F →L[ℂ] F := (Θb B p (bp Z p t y)).comp (vel Z p t y)

theorem Θg_change (hr : IsPoleWeight o r) {p p' : Fin k → PointFamily R o r} {t : ι → ℝ}
    {y : {j // Z.free j} → R.X} (hp : ∀ j, Z.pins t y j ∈ (p j).χ.source)
    (hp' : ∀ j, Z.pins t y j ∈ (p' j).χ.source) : Θg Z B p' t y = Θg Z B p t y := by
  have h1 : ∀ j, (p j).χ.symm ((bp Z p t y).2 j) = Z.pins t y j := fun j => (p j).χ.left_inv (hp j)
  have h2 : tau p p' (bp Z p t y) = bp Z p' t y := Prod.ext rfl (funext fun j => congrArg (p' j).χ (h1 j))
  refine ContinuousLinearMap.ext fun v => ?_
  have h3 : dtau p p' (bp Z p t y) (vel Z p t y v) = vel Z p' t y v := by
    rw [dtau_apply, vel_apply, vel_apply]
    refine Prod.ext rfl (funext fun j => ?_)
    exact (pinVel_change Z t y j (p j).hol (p' j).hol (hp j) (hp' j) v).symm
  have h4 := change_b B hr (bp_mem Z hp) (p' := p') (fun j => by rw [h1]; exact hp' j) (vel Z p t y v)
  rw [h2, h3] at h4
  exact h4

/-- The parameters of the cycle in the charts `χ`, as points of the base. -/
def cm (p : Fin k → PointFamily R o r) (χ : {j // Z.free j} → OpenPartialHomeomorph R.X ℂ)
    (q : Tan ι {j // Z.free j}) : Base R k := bp Z p q.1 (pt χ q.2)

/-- Near a point the pins stay in the domains. -/
theorem ev_src {χ : {j // Z.free j} → OpenPartialHomeomorph R.X ℂ} {q : Tan ι {j // Z.free j}} (hq : q.2 ∈ tg χ)
    {p : Fin k → PointFamily R o r} (hp : ∀ j, Z.pins q.1 (pt χ q.2) j ∈ (p j).χ.source) :
    ∀ᶠ q' : Tan ι {j // Z.free j} in 𝓝 q, q'.2 ∈ tg χ ∧ ∀ j, Z.pins q'.1 (pt χ q'.2) j ∈ (p j).χ.source := by
  refine (continuous_snd.continuousAt.eventually ((ChernWeil.tg_open χ).mem_nhds hq)).and
    (Filter.eventually_all.2 fun j => ?_)
  by_cases hj : Z.free j
  · have h1 := hp j
    simp only [pins_free Z _ _ hj] at h1 ⊢
    have h2 : ContinuousAt (fun q' : Tan ι {j // Z.free j} => (χ ⟨j, hj⟩).symm (q'.2 ⟨j, hj⟩)) q :=
      ContinuousAt.comp (g := (χ ⟨j, hj⟩).symm) (f := fun q' : Tan ι {j // Z.free j} => q'.2 ⟨j, hj⟩)
        ((χ ⟨j, hj⟩).continuousAt_symm (hq ⟨j, hj⟩ (mem_univ _))) (by fun_prop)
    exact h2.eventually ((p j).χ.open_source.mem_nhds h1)
  · have h1 := hp j
    simp only [pins_fixed Z _ _ hj] at h1 ⊢
    exact ((Z.x_smooth j).continuous.comp continuous_fst).continuousAt.eventually
      ((p j).χ.open_source.mem_nhds h1)

theorem cm_deriv {χ : {j // Z.free j} → OpenPartialHomeomorph R.X ℂ} (hχ : ∀ j, HolChart (χ j))
    {q : Tan ι {j // Z.free j}} (hq : q.2 ∈ tg χ) {p : Fin k → PointFamily R o r}
    (hp : ∀ j, Z.pins q.1 (pt χ q.2) j ∈ (p j).χ.source) : ContDiffAt ℝ ∞ (cm Z p χ) q ∧
      fderiv ℝ (cm Z p χ) q = (vel Z p q.1 (pt χ q.2)).comp (tanMap χ (pt χ q.2)) := by
  have hc : ContDiffAt ℝ ∞ (fun q : Tan ι {j // Z.free j} => Z.c q.1) q := Z.c_smooth.contDiffAt.comp q contDiffAt_fst
  have key : ∀ j, ContDiffAt ℝ ∞ (fun q : Tan ι {j // Z.free j} => (p j).χ (Z.pins q.1 (pt χ q.2) j)) q ∧
      ∀ v, fderiv ℝ (fun q : Tan ι {j // Z.free j} => (p j).χ (Z.pins q.1 (pt χ q.2) j)) q v =
        Z.pinVel q.1 (pt χ q.2) j (p j).χ (tanMap χ (pt χ q.2) v) := by
    intro j
    have h1 := hp j
    by_cases hj : Z.free j
    · simp only [pins_free Z _ _ hj] at h1 ⊢
      have hz := hq ⟨j, hj⟩ (mem_univ _)
      have h2 := analytic_trans (hχ ⟨j, hj⟩) (p j).hol hz h1
      let L : Tan ι {j // Z.free j} →L[ℝ] ℂ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : {j // Z.free j} => ℂ) ⟨j, hj⟩).comp
          (ContinuousLinearMap.snd ℝ (ι → ℝ) ({j // Z.free j} → ℂ))
      have h3 := HasFDerivAt.comp (g := fun z => (p j).χ ((χ ⟨j, hj⟩).symm z)) (f := L) q
        (h2.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ) L.hasFDerivAt
      refine ⟨ContDiffAt.comp (g := fun z => (p j).χ ((χ ⟨j, hj⟩).symm z)) (f := L) q
        ((h2.contDiffAt (n := ∞)).restrict_scalars ℝ) L.contDiff.contDiffAt, fun v => ?_⟩
      refine (congrArg (fun L : Tan ι {j // Z.free j} →L[ℝ] ℂ => L v) h3.fderiv).trans ?_
      rw [pinVel_free Z _ _ hj]
      have h4 := ChernWeil.deriv_charts (hχ ⟨j, hj⟩) (holChart_chartAt (pt χ q.2 ⟨j, hj⟩)) (p j).hol
        (x := pt χ q.2 ⟨j, hj⟩) ((χ ⟨j, hj⟩).map_target hz) (mem_chart_source ℂ _) h1
      have h5 : χ ⟨j, hj⟩ (pt χ q.2 ⟨j, hj⟩) = q.2 ⟨j, hj⟩ := (χ ⟨j, hj⟩).right_inv hz
      change v.2 ⟨j, hj⟩ • deriv (fun z => (p j).χ ((χ ⟨j, hj⟩).symm z)) (q.2 ⟨j, hj⟩) = _ *
        (deriv (fun z => chartAt ℂ (pt χ q.2 ⟨j, hj⟩) ((χ ⟨j, hj⟩).symm z)) (χ ⟨j, hj⟩ (pt χ q.2 ⟨j, hj⟩)) *
          v.2 ⟨j, hj⟩)
      rw [← mul_assoc, ← h4, h5, smul_eq_mul, mul_comm]
    · simp only [pins_fixed Z _ _ hj] at h1 ⊢
      have h2 := path_smooth Z j (p j).hol h1
      have h3 := HasFDerivAt.comp (g := fun t' => (p j).χ (Z.x j t'))
        (f := ContinuousLinearMap.fst ℝ (ι → ℝ) ({j // Z.free j} → ℂ)) q
        (h2.differentiableAt (by simp)).hasFDerivAt (ContinuousLinearMap.fst ℝ (ι → ℝ) ({j // Z.free j} → ℂ)).hasFDerivAt
      refine ⟨ContDiffAt.comp (g := fun t' => (p j).χ (Z.x j t'))
        (f := ContinuousLinearMap.fst ℝ (ι → ℝ) ({j // Z.free j} → ℂ)) q h2 contDiffAt_fst, fun v => ?_⟩
      refine (congrArg (fun L : Tan ι {j // Z.free j} →L[ℝ] ℂ => L v) h3.fderiv).trans ?_
      rw [pinVel_fixed Z _ _ hj]
      rfl
  refine ⟨hc.prodMk (contDiffAt_pi.2 fun j => (key j).1), ContinuousLinearMap.ext fun v => ?_⟩
  have h1 : HasFDerivAt (fun q : Tan ι {j // Z.free j} => Z.c q.1) ((fderiv ℝ Z.c q.1).comp
      (ContinuousLinearMap.fst ℝ (ι → ℝ) ({j // Z.free j} → ℂ))) q :=
    HasFDerivAt.comp q ((Z.c_smooth.differentiable (by simp)) q.1).hasFDerivAt hasFDerivAt_fst
  have h2 := h1.prodMk (hasFDerivAt_pi.2 fun j => ((key j).1.differentiableAt (by simp)).hasFDerivAt)
  refine (congrArg (fun L : Tan ι {j // Z.free j} →L[ℝ] Base R k => L v) h2.fderiv).trans ?_
  rw [ContinuousLinearMap.comp_apply, vel_apply]
  exact Prod.ext rfl (funext fun j => (key j).2 v)

end Cycle

/-! ### The connections on the cycle -/

section Main

open ChernWeil (pt tg src ch)

variable {R : RefSurface} {A : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} {M : MagLine R A} {F : Type}
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {W : FockRep M.Space F} {N : ℕ}
  {a : closedForms R.X} {o : R.X} {r : R.X → ℝ}

theorem form_compr {G W' : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] {T : W' → G →L[ℂ] F} {U : W' → F →L[ℂ] G} {V : W' → G →L[ℂ] G}
    {Φ : W' → F →L[ℂ] F} {c : W' → W' →L[ℝ] ℂ} {q : W'} (h : Iso (T q) (U q) (V q) (Φ q)) (u : W') :
    Φ q * form T U Φ c q u * Φ q = form T U Φ c q u := by
  ext ψ
  simp only [form_apply, mul_apply_eq_comp, sub_apply, smul_apply, ContinuousLinearMap.comp_apply, map_sub, map_smul,
    h.ΦΦ, h.UΦ]

/-- A family at each point. -/
def fam (hr : IsPoleWeight o r) (x : R.X) : PointFamily R o r := (exists_pointFamily R o r hr x).choose

theorem fam_mem (hr : IsPoleWeight o r) (x : R.X) : x ∈ (fam hr x).χ.source :=
  (exists_pointFamily R o r hr x).choose_spec

theorem fderiv_per {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : (ι → ℝ) → E} {d : ι → ℝ} {c : E}
    (h : ∀ x, f (x + d) = f x + c) (t : ι → ℝ) : fderiv ℝ f (t + d) = fderiv ℝ f t := by
  rw [← fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := t) d, funext h, fderiv_add_const]

variable (hr : IsPoleWeight o r) (B : PinBundle M W N k a o r) (Z : ProductCycle R k ι)

/-- The families at the pins of the cycle. -/
def pf (t : ι → ℝ) (y : {j // Z.free j} → R.X) (j : Fin k) : PointFamily R o r := fam hr (Z.pins t y j)

theorem pf_mem (t : ι → ℝ) (y : {j // Z.free j} → R.X) (j : Fin k) :
    Z.pins t y j ∈ (pf hr Z t y j).χ.source := fam_mem hr _

theorem pins_per (i : ι) (t : ι → ℝ) (y : {j // Z.free j} → R.X) : Z.pins (t + Pi.single i 1) y = Z.pins t y := by
  funext j
  by_cases hj : Z.free j
  · rw [pins_free Z _ _ hj, pins_free Z _ _ hj]
  · rw [pins_fixed Z _ _ hj, pins_fixed Z _ _ hj, Z.x_per]

/-- The unitaries of the periods. -/
theorem exists_period (i : ι) : ∃ Γ : F ≃ₗᵢ[ℂ] F, ∀ t y ψ,
    Φg M W N a Z (t + Pi.single i 1) y (Γ ψ) = Γ (Φg M W N a Z t y ψ) ∧
    ∀ v, Θg Z B (pf hr Z (t + Pi.single i 1) y) (t + Pi.single i 1) y v (Γ ψ) =
      Γ (Θg Z B (pf hr Z t y) t y v ψ) := by
  choose n hn using Z.c_per i
  let m : Fin R.g ⊕ Fin R.g → ℝ := fun l => (n l : ℝ)
  have hc : ∀ t, Z.c (t + Pi.single i 1) = Z.c t + m := fun t => funext fun l => hn l t
  have hG : IsGauge (∑ l, m l • R.basis.e l) fun x => ∏ l, R.basis.G l x ^ n l :=
    IsGauge.sum Finset.univ fun l _ => (R.basis.gauge l).int (n l)
  obtain ⟨Γ, h1, h2⟩ := period_b B hr m hG
  refine ⟨Γ, fun t y ψ => ⟨?_, fun v => ?_⟩⟩
  · rw [Φg, pins_per, hc, h1]
    rfl
  · have e1 : pf hr Z (t + Pi.single i 1) y = pf hr Z t y := by
      funext j
      rw [pf, pins_per]
      rfl
    rw [e1]
    set p := pf hr Z t y with hpd
    have e2 : bp Z p (t + Pi.single i 1) y = ((bp Z p t y).1 + m, (bp Z p t y).2) := by
      rw [bp, hc, pins_per]
      rfl
    have e3 : vel Z p (t + Pi.single i 1) y v = vel Z p t y v := by
      rw [vel_apply, vel_apply, fderiv_per hc]
      refine Prod.ext rfl (funext fun j => ?_)
      change Z.pinVel _ y j (p j).χ v = Z.pinVel t y j (p j).χ v
      by_cases hj : Z.free j
      · rw [pinVel_free Z _ _ hj, pinVel_free Z _ _ hj]
      · rw [pinVel_fixed Z _ _ hj, pinVel_fixed Z _ _ hj,
          fderiv_per (f := fun t' => (p j).χ (Z.x j t')) (c := 0) fun t' => by rw [Z.x_per, add_zero]]
    change Θb B p (bp Z p (t + Pi.single i 1) y) (vel Z p (t + Pi.single i 1) y v) (Γ ψ) = _
    rw [e2, e3]
    exact h2 p (bp Z p t y) (bp_mem Z (pf_mem hr Z t y)) _ ψ

omit [CompleteSpace F] in
theorem map_real (Γ : F ≃ₗᵢ[ℂ] F) (s : ℝ) (x : F) : Γ (s • x) = s • Γ x := by
  rw [← Complex.coe_smul s x, map_smul, Complex.coe_smul]

/-- The path from the projected connection to the model connection. -/
def conn (s : ℝ) : CycleConn R ι {j // Z.free j} F where
  Φ := Φg M W N a Z
  θ t y := s • Θg Z B (pf hr Z t y) t y
  proj _ _ := isStarProjection_starProjection
  fin t y := by
    have h := iso_b B (bp_mem Z (pf_mem hr Z t y))
    rw [Pb_bp Z (pf_mem hr Z t y)] at h
    have : FiniteDimensional ℂ (LinearMap.range (Vb B (pf hr Z t y) (bp Z (pf hr Z t y) t y) :
      B.F₁ →ₗ[ℂ] B.F₁)) := finite_V B _
    refine Submodule.finiteDimensional_of_le (S₂ := (LinearMap.range (Vb B (pf hr Z t y) (bp Z (pf hr Z t y) t y) :
      B.F₁ →ₗ[ℂ] B.F₁)).map (Tb B (pf hr Z t y) (bp Z (pf hr Z t y) t y) : B.F₁ →ₗ[ℂ] F)) ?_
    rintro _ ⟨ψ, rfl⟩
    exact ⟨_, ⟨Ub B (pf hr Z t y) (bp Z (pf hr Z t y) t y) ψ, h.VU ψ⟩, h.TU ψ⟩
  comp t y v := by
    have h := form_compr (c := cb N (pf hr Z t y)) (iso_b B (bp_mem Z (pf_mem hr Z t y)))
      (vel Z (pf hr Z t y) t y v)
    rw [Pb_bp Z (pf_mem hr Z t y)] at h
    change Φg M W N a Z t y * (s • Θg Z B (pf hr Z t y) t y v) * Φg M W N a Z t y = s • Θg Z B (pf hr Z t y) t y v
    rw [mul_smul_comm, smul_mul_assoc]
    exact congrArg (s • ·) h
  Γ i := (exists_period hr B Z i).choose
  per i t y ψ := by
    have h := (exists_period hr B Z i).choose_spec t y ψ
    refine ⟨h.1, fun v => ?_⟩
    change s • Θg Z B (pf hr Z (t + Pi.single i 1) y) (t + Pi.single i 1) y v _ =
      (exists_period hr B Z i).choose (s • Θg Z B (pf hr Z t y) t y v ψ)
    rw [h.2 v, map_real]

/-- The one-form in charts, for any choice of the families. -/
theorem Θg_chart {χ : {j // Z.free j} → OpenPartialHomeomorph R.X ℂ} (hχ : ∀ j, HolChart (χ j))
    {q : Tan ι {j // Z.free j}} (hq : q.2 ∈ tg χ) {p : Fin k → PointFamily R o r}
    (hp : ∀ j, Z.pins q.1 (pt χ q.2) j ∈ (p j).χ.source) :
    (Θg Z B (pf hr Z q.1 (pt χ q.2)) q.1 (pt χ q.2)).comp (tanMap χ (pt χ q.2)) =
      (Θb B p (cm Z p χ q)).comp (fderiv ℝ (cm Z p χ) q) := by
  rw [Θg_change Z B hr hp (pf_mem hr Z _ _), (cm_deriv Z hχ hq hp).2]
  rfl

/-- The connections depend smoothly on all parameters. -/
theorem conn_smooth (χ : {j // Z.free j} → OpenPartialHomeomorph R.X ℂ) (hχ : ∀ j, HolChart (χ j)) :
    ContDiffOn ℝ ∞ (fun q : ℝ × Tan ι {j // Z.free j} => (conn hr B Z q.1).chartΦ χ q.2)
      (univ ×ˢ (univ ×ˢ univ.pi fun j => (χ j).target)) ∧
    ContDiffOn ℝ ∞ (fun q : ℝ × Tan ι {j // Z.free j} => (conn hr B Z q.1).chartθ χ q.2)
      (univ ×ˢ (univ ×ˢ univ.pi fun j => (χ j).target)) := by
  have key : ∀ q : ℝ × Tan ι {j // Z.free j}, q.2.2 ∈ tg χ →
      ContDiffAt ℝ ∞ (fun q : ℝ × Tan ι {j // Z.free j} => (conn hr B Z q.1).chartΦ χ q.2) q ∧
      ContDiffAt ℝ ∞ (fun q : ℝ × Tan ι {j // Z.free j} => (conn hr B Z q.1).chartθ χ q.2) q := by
    intro q hq
    set p := pf hr Z q.2.1 (pt χ q.2.2)
    have hp : ∀ j, Z.pins q.2.1 (pt χ q.2.2) j ∈ (p j).χ.source := pf_mem hr Z _ _
    have hev := (continuous_snd.continuousAt (x := q)).eventually (ev_src Z hq hp)
    have hl := loc_b B hr (bp_mem Z hp)
    have hc : ContDiffAt ℝ ∞ (cm Z p χ) q.2 := (cm_deriv Z hχ hq hp).1
    have hc' : ContDiffAt ℝ ∞ (fun q : ℝ × Tan ι {j // Z.free j} => cm Z p χ q.2) q := hc.comp q contDiffAt_snd
    have hd : ContDiffAt ℝ ∞ (fun q : ℝ × Tan ι {j // Z.free j} => fderiv ℝ (cm Z p χ) q.2) q :=
      ContDiffAt.comp (g := fderiv ℝ (cm Z p χ)) q (hc.fderiv_right (m := ∞) (by simp)) contDiffAt_snd
    constructor
    · refine (ContDiffAt.comp (g := Pb M W N a p) q hl.Φs hc').congr_of_eventuallyEq ?_
      filter_upwards [hev] with q' hq'
      exact (Pb_bp Z hq'.2).symm
    · refine (contDiffAt_fst.smul ((ContDiffAt.comp (g := Θb B p) q hl.form_smooth hc').clm_comp
        hd)).congr_of_eventuallyEq ?_
      filter_upwards [hev] with q' hq'
      change (q'.1 • Θg Z B (pf hr Z q'.2.1 (pt χ q'.2.2)) q'.2.1 (pt χ q'.2.2)).comp (tanMap χ (pt χ q'.2.2)) = _
      rw [ContinuousLinearMap.smul_comp, Θg_chart hr B Z hχ hq'.1 hq'.2]
      rfl
  exact ⟨fun q hq => (key q hq.2.2).1.contDiffWithinAt, fun q hq => (key q hq.2.2).2.contDiffWithinAt⟩

/-- **The curvature of the model connection.** -/
theorem chern_conn (t : ι → ℝ) (y : {j // Z.free j} → R.X) {p : Fin k → PointFamily R o r}
    (hp : ∀ j, Z.pins t y j ∈ (p j).χ.source) (u v : Tan ι {j // Z.free j}) : (conn hr B Z 1).chernAt t y u v =
      Tb B p (bp Z p t y) ∘L (chern B.V (Z.redFlux p t y) (Z.redVel p t y u) (Z.redVel p t y v) +
        Z.lineTerm N p t y u v • B.V (Z.redFlux p t y)) ∘L Ub B p (bp Z p t y) := by
  let q₀ : Tan ι {j // Z.free j} := (t, fun j => chartAt ℂ (y j) (y j))
  have hy : pt (ch y) q₀.2 = y := ChernWeil.pt_ch y
  have hq : q₀.2 ∈ tg (ch y) := fun j _ => (chartAt ℂ (y j)).map_source (mem_chart_source ℂ _)
  have hp' : ∀ j, Z.pins q₀.1 (pt (ch y) q₀.2) j ∈ (p j).χ.source := by rw [hy]; exact hp
  have hcm : cm Z p (ch y) q₀ = bp Z p t y := by rw [cm, hy]
  obtain ⟨hc, hd⟩ := cm_deriv Z (ChernWeil.ch_hol y) hq hp'
  have hdu : ∀ u, fderiv ℝ (cm Z p (ch y)) q₀ u = vel Z p t y u := by
    intro u
    rw [hd, ContinuousLinearMap.comp_apply, hy, ChernWeil.tanMap_self]
  have hl := loc_b B hr (bp_mem Z hp)
  have hev := ev_src Z hq hp'
  have eΦ : (conn hr B Z 1).chartΦ (ch y) q₀ = (conn hr B Z 1).Φ t y := by
    change (conn hr B Z 1).Φ t (pt (ch y) q₀.2) = _
    rw [hy]
  have eθ : ∀ u, (conn hr B Z 1).chartθ (ch y) q₀ u = (conn hr B Z 1).θ t y u := by
    intro u
    change (conn hr B Z 1).θ t (pt (ch y) q₀.2) (tanMap (ch y) (pt (ch y) q₀.2) u) = _
    rw [hy, ChernWeil.tanMap_self]
  have e1 : (conn hr B Z 1).chernAt t y u v = (I / (2 * Real.pi)) •
      ChernWeil.cwf ((conn hr B Z 1).chartΦ (ch y) q₀) (fderiv ℝ ((conn hr B Z 1).chartΦ (ch y)) q₀)
        ((conn hr B Z 1).chartθ (ch y) q₀) (fderiv ℝ ((conn hr B Z 1).chartθ (ch y)) q₀) u v := by
    simp only [ChernWeil.cwf, eθ]
    simp only [CycleConn.chernAt, curvature]
    rw [← eΦ]
  have e2 := ChernWeil.cwf_nat (Φ := Pb M W N a p) (θ := Θb B p) (Φ₁ := (conn hr B Z 1).chartΦ (ch y))
    (θ₁ := (conn hr B Z 1).chartθ (ch y)) (φ := cm Z p (ch y)) (x := q₀) hc
    (by rw [hcm]; exact hl.Φs.differentiableAt (by simp))
    (by rw [hcm]; exact hl.form_smooth.differentiableAt (by simp))
    (hev.mono fun q hq => (Pb_bp Z hq.2).symm)
    (hev.mono fun q hq => by
      change ((1 : ℝ) • Θg Z B (pf hr Z q.1 (pt (ch y) q.2)) q.1 (pt (ch y) q.2)).comp
        (tanMap (ch y) (pt (ch y) q.2)) = _
      rw [one_smul, Θg_chart hr B Z (ChernWeil.ch_hol y) hq.1 hq.2]) u v
  rw [e1, e2, hcm, hdu, hdu, curv_b B hr (bp_mem Z hp), fderiv_flux p (bp_mem Z hp), fderiv_flux p (bp_mem Z hp),
    vel_apply, vel_apply]
  rfl

end Main

end PinConn

/-- **The model connection.** There are a connection `E` on the ground spaces over the cycle and the projected
connection `E₀` on the same family, and the Chern character forms of `E` are the ones of `V` plus the
scalar. -/
theorem exists_pinConn {M : MagLine R A} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {W : FockRep M.Space F} {N : ℕ} {a : closedForms R.X} {o : R.X} {r : R.X → ℝ}
    (hr : IsPoleWeight o r) (B : PinBundle M W N k a o r) (Z : ProductCycle R k ι) :
    ∃ E : ℝ → CycleConn R ι {j // Z.free j} F,
      (∀ s t y, (E s).Φ t y = M.P W (a + ∑ l, Z.c t l • R.basis.e l) (divisor (Z.pins t y)) N) ∧
      (∀ t y, (E 0).θ t y = 0) ∧ (∀ s, (E s).Γ = (E 0).Γ) ∧
      (∀ χ : {j // Z.free j} → OpenPartialHomeomorph R.X ℂ, (∀ j, HolChart (χ j)) →
        ContDiffOn ℝ ∞ (fun q : ℝ × Tan ι {j // Z.free j} => (E q.1).chartΦ χ q.2)
          (univ ×ˢ (univ ×ˢ univ.pi fun j => (χ j).target)) ∧
        ContDiffOn ℝ ∞ (fun q : ℝ × Tan ι {j // Z.free j} => (E q.1).chartθ χ q.2)
          (univ ×ˢ (univ ×ˢ univ.pi fun j => (χ j).target))) ∧
      ∀ t y (p : Fin k → PointFamily R o r), (∀ j, Z.pins t y j ∈ (p j).χ.source) →
        ∀ (m : ℕ) (v : Fin m × Fin 2 → Tan ι {j // Z.free j}),
          chernChar (LinearMap.range ((E 1).Φ t y : F →ₗ[ℂ] F)).topologicalClosure m
              (fun q q' => (E 1).chernAt t y (v q) (v q')) =
            chernChar (LinearMap.range (B.V (Z.redFlux p t y) : B.F₁ →ₗ[ℂ] B.F₁)).topologicalClosure m
              (fun q q' => chern B.V (Z.redFlux p t y) (Z.redVel p t y (v q)) (Z.redVel p t y (v q')) +
                Z.lineTerm N p t y (v q) (v q') • B.V (Z.redFlux p t y)) := by
  refine ⟨PinConn.conn hr B Z, fun _ _ _ => rfl, fun t y => zero_smul ℝ (PinConn.Θg Z B (PinConn.pf hr Z t y) t y), fun _ => rfl,
    fun χ hχ => PinConn.conn_smooth hr B Z χ hχ, fun t y p hp m v => ?_⟩
  have h := PinConn.iso_b B (PinConn.bp_mem Z hp)
  rw [PinConn.Pb_bp Z hp] at h
  refine PinConn.chernChar_iso h (B.V_proj _) ((PinConn.conn hr B Z 1).proj t y) _ _ (fun q q' x => ?_)
    fun q q' => PinConn.chern_conn hr B Z t y hp (v q) (v q')
  have hV : ∀ x, B.V (Z.redFlux p t y) (B.V (Z.redFlux p t y) x) = B.V (Z.redFlux p t y) x := h.VV
  change B.V (Z.redFlux p t y) _ = _
  simp only [chern, curvature, add_apply, smul_apply, mul_apply_eq_comp, map_add, map_smul, hV]

end LaughlinBerry
