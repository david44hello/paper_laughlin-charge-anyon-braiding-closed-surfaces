-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.Ranks
public import LaughlinBerry.TwoForm

@[expose] public section

/-!
# The curvature is a scalar in genus at least two

The curvature in the directions of two closed forms is `(∫ b ∧ b') M` up to small errors, with one matrix
`M`. The first two Chern characters give the means of `tr M` and `tr M²` over the torus of fluxes. Both
traces are constant up to rapidly small errors, so the variance of `M` tends to zero at every flux.

For the trace with exact forms we change the symplectic basis by exact forms: by Stokes it stays symplectic,
and the Chern character of degree one is known for every basis. In genus zero the ground spaces are lines, and
the trace for two exact forms vanishes, since the two families of gauge transformations commute.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex LaughlinSurface

noncomputable section

namespace LaughlinBerry

/-- **Scalar curvature in the limit**: `(i/2π) F(b, b')` tends to `-(1/3) ∫ b ∧ b'`, uniformly in the line,
the flux and the pins. -/
def FluxScalar (R : RefSurface) (A : ℝ) (k : ℕ) : Prop := ∀ (b b' : closedForms R.X) (ε : ℝ), 0 < ε →
  Eventually R A k fun M N F _ _ _ W a D =>
    ‖M.chernAt W N a D b b' + ((1 / 3 * pairing R.h R.area b b' : ℝ) : ℂ) • M.P W a D N‖ ≤ ε

/-- The curvature is `-(1/3) ∫ b ∧ b'` up to `ε`, for the forms of the symplectic basis and for this one
line, at all fluxes. -/
def LineData.Near {R : RefSurface} (M : LineData R.X) {F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (W : FockRep M.Space F) (N : ℕ) (D : R.X →₀ ℕ) (ε : ℝ) : Prop :=
  ∀ (a : closedForms R.X) (l l' : Fin R.g ⊕ Fin R.g), ‖M.chernAt W N a D (R.basis.e l) (R.basis.e l') +
    ((1 / 3 * pairing R.h R.area (R.basis.e l) (R.basis.e l') : ℝ) : ℂ) • M.P W a D N‖ ≤ ε

namespace HigherGenus

/-! ### Traces of compressions -/

section Trace

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem trOn_add (G : Submodule ℂ F) [G.HasOrthogonalProjection] (S T : F →L[ℂ] F) :
    trOn G (S + T) = trOn G S + trOn G T := by
  simp [trOn, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp]

theorem trOn_smul (G : Submodule ℂ F) [G.HasOrthogonalProjection] (c : ℂ) (T : F →L[ℂ] F) :
    trOn G (c • T) = c * trOn G T := by
  simp [trOn, ContinuousLinearMap.smul_comp]

theorem trOn_sub (G : Submodule ℂ F) [G.HasOrthogonalProjection] (S T : F →L[ℂ] F) :
    trOn G (S - T) = trOn G S - trOn G T := by
  simp [trOn, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]

theorem trOn_eq_sum (G : Submodule ℂ F) [G.HasOrthogonalProjection] {ι : Type} [Fintype ι]
    (b : OrthonormalBasis ι ℂ G) (T : F →L[ℂ] F) :
    trOn G T = ∑ i, ⟪(b i : F), T (b i)⟫_ℂ := by
  rw [trOn, LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ⟪b i, G.orthogonalProjectionOnto (T (b i))⟫_ℂ = ⟪(b i : F), T (b i)⟫_ℂ :=
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (b i) (T (b i))
  exact h

/-- The trace is bounded by the dimension times the norm. -/
theorem norm_trOn_le (G : Submodule ℂ F) [G.HasOrthogonalProjection] [FiniteDimensional ℂ G]
    (T : F →L[ℂ] F) : ‖trOn G T‖ ≤ Module.finrank ℂ G * ‖T‖ := by
  rw [trOn_eq_sum G (stdOrthonormalBasis ℂ G)]
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ i ∈ (Finset.univ : Finset (Fin (Module.finrank ℂ G))),
      ‖⟪(stdOrthonormalBasis ℂ G i : F), T (stdOrthonormalBasis ℂ G i)⟫_ℂ‖ ≤ ‖T‖ := by
    intro i _
    have h1 : ‖(stdOrthonormalBasis ℂ G i : F)‖ = 1 := (stdOrthonormalBasis ℂ G).orthonormal.1 i
    calc _ ≤ ‖(stdOrthonormalBasis ℂ G i : F)‖ * ‖T (stdOrthonormalBasis ℂ G i)‖ := norm_inner_le_norm _ _
      _ ≤ 1 * (‖T‖ * 1) := by
          rw [h1]
          gcongr
          exact (T.le_opNorm _).trans_eq (by rw [h1])
      _ = ‖T‖ := by ring
  refine (Finset.sum_le_sum h).trans ?_
  simp

/-- For an operator that lives on `G` the trace on a larger subspace is the same. -/
theorem trOn_mono {G H : Submodule ℂ F} [G.HasOrthogonalProjection] [H.HasOrthogonalProjection]
    [FiniteDimensional ℂ G] [FiniteDimensional ℂ H] (hGH : G ≤ H) {T : F →L[ℂ] F}
    (h1 : G.starProjection * T = T) (h2 : T * G.starProjection = T) : trOn H T = trOn G T := by
  let j : G →ₗ[ℂ] H := Submodule.inclusion hGH
  let p : H →ₗ[ℂ] G := (G.orthogonalProjectionOnto : F →ₗ[ℂ] G) ∘ₗ H.subtype
  let TG : G →ₗ[ℂ] G := ((G.orthogonalProjectionOnto ∘L T ∘L G.subtypeL : G →L[ℂ] G) : G →ₗ[ℂ] G)
  have e1 : ((H.orthogonalProjectionOnto ∘L T ∘L H.subtypeL : H →L[ℂ] H) : H →ₗ[ℂ] H) = j ∘ₗ (TG ∘ₗ p) := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    have h3 : T (G.starProjection (x : F)) = T x := congrArg (fun S : F →L[ℂ] F => S x) h2
    have h4 : G.starProjection (T (x : F)) = T x := congrArg (fun S : F →L[ℂ] F => S x) h1
    have h5 : T (x : F) ∈ G := by rw [← h4]; exact Submodule.starProjection_apply_mem G _
    have h6 : H.starProjection (T (x : F)) = T x := Submodule.starProjection_eq_self_iff.2 (hGH h5)
    change H.starProjection (T (x : F)) = G.starProjection (T (G.starProjection (x : F)))
    rw [h3, h4, h6]
  have e2 : (TG ∘ₗ p) ∘ₗ j = TG := by
    refine LinearMap.ext fun x => ?_
    have h3 : p (j x) = x := Subtype.ext (Submodule.starProjection_eq_self_iff.2 x.2)
    change TG (p (j x)) = TG x
    rw [h3]
  rw [trOn, e1, LinearMap.trace_comp_comm', e2]
  rfl

/-- The traces of two operators that live on subspaces of dimension `r` differ by at most `2 r` times the
norm of the difference. -/
theorem norm_trOn_sub_le {G G' : Submodule ℂ F} [G.HasOrthogonalProjection] [G'.HasOrthogonalProjection]
    [FiniteDimensional ℂ G] [FiniteDimensional ℂ G'] {r : ℕ} (hG : Module.finrank ℂ G = r)
    (hG' : Module.finrank ℂ G' = r) {T T' : F →L[ℂ] F} (h1 : G.starProjection * T = T)
    (h2 : T * G.starProjection = T) (h1' : G'.starProjection * T' = T') (h2' : T' * G'.starProjection = T') :
    ‖trOn G T - trOn G' T'‖ ≤ 2 * r * ‖T - T'‖ := by
  rw [← trOn_mono (le_sup_left : G ≤ G ⊔ G') h1 h2, ← trOn_mono (le_sup_right : G' ≤ G ⊔ G') h1' h2',
    ← trOn_sub]
  refine (norm_trOn_le _ _).trans ?_
  have h3 := Submodule.finrank_add_le_finrank_add_finrank G G'
  rw [hG, hG'] at h3
  have h4 : (Module.finrank ℂ (G ⊔ G' : Submodule ℂ F) : ℝ) ≤ 2 * r := by
    have : Module.finrank ℂ (G ⊔ G' : Submodule ℂ F) ≤ 2 * r := by omega
    exact_mod_cast this
  exact mul_le_mul_of_nonneg_right h4 (norm_nonneg _)

/-- For a self-adjoint operator on `G` the norm is bounded by the Hilbert-Schmidt norm. -/
theorem norm_sq_le_trOn {G : Submodule ℂ F} [G.HasOrthogonalProjection] [FiniteDimensional ℂ G]
    {T : F →L[ℂ] F} (hT : IsSelfAdjoint T) (h2 : T * G.starProjection = T) :
    ‖T‖ ^ 2 ≤ (trOn G (T * T)).re := by
  let b := stdOrthonormalBasis ℂ G
  have e1 : (trOn G (T * T)).re = ∑ i, ‖T (b i)‖ ^ 2 := by
    rw [trOn_eq_sum G b, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h3 : ⟪(b i : F), (T * T) (b i)⟫_ℂ = ⟪T (b i), T (b i)⟫_ℂ := (hT.isSymmetric _ _).symm
    rw [h3, inner_self_eq_norm_sq_to_K]
    norm_cast
  have h0 : 0 ≤ (trOn G (T * T)).re := by rw [e1]; positivity
  have h3 : ‖T‖ ≤ √((trOn G (T * T)).re) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    have h4 : T x = ∑ i, ⟪(b i : F), x⟫_ℂ • T (b i) := by
      have h5 : G.starProjection x = ∑ i, ⟪(b i : F), x⟫_ℂ • (b i : F) := by
        have h6 := congrArg Subtype.val (b.sum_repr (G.orthogonalProjectionOnto x))
        change _ = G.starProjection x at h6
        rw [← h6, AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Submodule.coe_smul, b.repr_apply_apply]
        congr 1
        exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (b i) x
      have h7 : T (G.starProjection x) = T x := congrArg (fun S : F →L[ℂ] F => S x) h2
      rw [← h7, h5, map_sum]
      simp only [map_smul]
    have h8 : ∑ i, ‖⟪(b i : F), x⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have ho : Orthonormal ℂ fun i => (b i : F) :=
        (G.subtypeₗᵢ.orthonormal_comp_iff).2 b.orthonormal
      exact ho.sum_inner_products_le x
    calc ‖T x‖ ≤ ∑ i, ‖⟪(b i : F), x⟫_ℂ‖ * ‖T (b i)‖ := by
          rw [h4]
          exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => norm_smul _ _)
      _ ≤ √(∑ i, ‖⟪(b i : F), x⟫_ℂ‖ ^ 2) * √(∑ i, ‖T (b i)‖ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ ‖x‖ * √(∑ i, ‖T (b i)‖ ^ 2) := by
          gcongr
          exact Real.sqrt_le_iff.2 ⟨norm_nonneg _, h8⟩
      _ = _ := by rw [e1, mul_comm]
  calc ‖T‖ ^ 2 ≤ √((trOn G (T * T)).re) ^ 2 := by gcongr
    _ = _ := Real.sq_sqrt h0

end Trace

/-! ### The form `chern` is bilinear, alternating and self-adjoint -/

section Chern

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (Φ : V → F →L[ℂ] F) (p : V)

theorem chern_add_left (u u' v : V) : chern Φ p (u + u') v = chern Φ p u v + chern Φ p u' v := by
  simp only [chern, curvature, map_add, ← smul_add]
  congr 1
  noncomm_ring

theorem chern_smul_left (r : ℝ) (u v : V) : chern Φ p (r • u) v = (r : ℂ) • chern Φ p u v := by
  have h (T : F →L[ℂ] F) : r • T = (r : ℂ) • T := (Complex.coe_smul r T).symm
  simp only [chern, curvature, map_smul, h, smul_mul_assoc, mul_smul_comm, ← smul_sub]
  rw [smul_comm]

theorem chern_swap (u v : V) : chern Φ p v u = -chern Φ p u v := by
  simp only [chern, curvature, ← smul_neg]
  congr 1
  noncomm_ring

theorem chern_self (u : V) : chern Φ p u u = 0 := by
  simp [chern, curvature]

variable {Φ}

theorem fderiv_symm [CompleteSpace F] (h : ∀ q, IsSelfAdjoint (Φ q)) (u : V) : IsSelfAdjoint (fderiv ℝ Φ p u) := by
  have h1 : fderiv ℝ (fun q => star (Φ q)) p =
      ((starL' ℝ : (F →L[ℂ] F) ≃L[ℝ] (F →L[ℂ] F)) : (F →L[ℂ] F) →L[ℝ] (F →L[ℂ] F)) ∘L fderiv ℝ Φ p :=
    fderiv_star
  have h2 : (fun q => star (Φ q)) = Φ := funext fun q => (h q).star_eq
  rw [h2] at h1
  have h3 := congrArg (fun T : V →L[ℝ] F →L[ℂ] F => T u) h1
  exact h3.symm

theorem chern_symm [CompleteSpace F] (h : ∀ q, IsSelfAdjoint (Φ q)) (u v : V) : IsSelfAdjoint (chern Φ p u v) := by
  have h1 := (fderiv_symm p h u).star_eq
  have h2 := (fderiv_symm p h v).star_eq
  rw [IsSelfAdjoint, chern, curvature, star_smul, star_mul, star_mul, star_sub, star_mul, star_mul, h1, h2,
    (h p).star_eq]
  have h3 : star (I / (2 * Real.pi) : ℂ) = -(I / (2 * Real.pi)) := by
    simp [neg_div]
  rw [h3, neg_smul, ← smul_neg]
  congr 1
  noncomm_ring

theorem mul_chern (h : Φ p * Φ p = Φ p) (u v : V) :
    Φ p * chern Φ p u v = chern Φ p u v ∧ chern Φ p u v * Φ p = chern Φ p u v := by
  constructor
  · rw [chern, curvature, mul_smul_comm, ← mul_assoc, ← mul_assoc, h]
  · rw [chern, curvature, smul_mul_assoc, mul_assoc, h]

theorem continuous_chern (h : ContDiff ℝ ∞ Φ) (u v : V) : Continuous fun q => chern Φ q u v := by
  have h1 : Continuous fun q => fderiv ℝ Φ q := h.continuous_fderiv (by simp)
  have h2 : ∀ w, Continuous fun q => fderiv ℝ Φ q w := fun w => h1.clm_apply continuous_const
  have h3 := h.continuous
  unfold chern curvature
  exact (continuous_const (y := (I / (2 * Real.pi) : ℂ))).smul ((h3.mul (((h2 u).mul (h2 v)).sub ((h2 v).mul (h2 u)))).mul h3)

/-- The form in new linear coordinates. -/
theorem chern_comp {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] (ℓ : V' →L[ℝ] V) (q : V') (p₀ : V)
    (h : DifferentiableAt ℝ Φ (p₀ + ℓ q)) (u v : V') :
    chern (fun q => Φ (p₀ + ℓ q)) q u v = chern Φ (p₀ + ℓ q) (ℓ u) (ℓ v) := by
  have h1 : HasFDerivAt (fun q => p₀ + ℓ q) ℓ q := ℓ.hasFDerivAt.const_add p₀
  have h2 : fderiv ℝ (fun q => Φ (p₀ + ℓ q)) q = (fderiv ℝ Φ (p₀ + ℓ q)).comp ℓ :=
    (h.hasFDerivAt.comp q h1).fderiv
  simp only [chern, curvature, h2, ContinuousLinearMap.comp_apply]

end Chern

/-! ### The density of `a ∧ b` -/

section Wedge

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

theorem wedge_add_left (h : SurfMetric X) (a a' b : closedForms X) (x : X) :
    wedge h (a + a') b x = wedge h a b x + wedge h a' b x := by
  have h1 : (a + a').1 (chartAt ℂ x) (chartAt ℂ x x) =
    a.1 (chartAt ℂ x) (chartAt ℂ x x) + a'.1 (chartAt ℂ x) (chartAt ℂ x x) := rfl
  rw [wedge, wedge, wedge, h1, map_add, add_mul, Complex.add_im]
  ring

theorem wedge_smul_left (h : SurfMetric X) (r : ℝ) (a b : closedForms X) (x : X) :
    wedge h (r • a) b x = r * wedge h a b x := by
  have h1 : (r • a).1 (chartAt ℂ x) (chartAt ℂ x x) = (r : ℂ) * a.1 (chartAt ℂ x) (chartAt ℂ x x) :=
    Complex.real_smul
  rw [wedge, wedge, h1, map_mul, conj_ofReal, mul_assoc, im_ofReal_mul]
  ring

theorem wedge_swap (h : SurfMetric X) (a b : closedForms X) (x : X) : wedge h b a x = -wedge h a b x := by
  rw [wedge, wedge]
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- The density in any chart. -/
theorem wedge_chart [IsManifold 𝓘(ℂ) ω X] (h : SurfMetric X) {χ : OpenPartialHomeomorph X ℂ}
    (hχ : HolChart χ) {x : X} (hx : x ∈ χ.source) (a b : closedForms X) :
    wedge h a b x = 4 * (conj (a.1 χ (χ x)) * b.1 χ (χ x)).im / h.dens χ (χ x) := by
  set c := chartAt ℂ x with hc
  have hch : HolChart c := holChart_chartAt x
  have hcx : x ∈ c.source := mem_chart_source ℂ x
  have hd := h.pos χ hχ _ (χ.map_source hx)
  set d := deriv (fun z => χ (c.symm z)) (c x) with hdd
  have hd0 : d ≠ 0 := deriv_trans_ne h hch hχ hcx hx
  have hd1 : 0 < ‖d‖ ^ 2 := by have := norm_pos_iff.2 hd0; positivity
  rw [wedge, ← hc, a.2.2.1 c χ hch hχ x ⟨hcx, hx⟩, b.2.2.1 c χ hch hχ x ⟨hcx, hx⟩,
    h.change c χ hch hχ x ⟨hcx, hx⟩, ← hdd]
  have h1 : conj (a.1 χ (χ x) * conj d) * (b.1 χ (χ x) * conj d) =
      ((‖d‖ ^ 2 : ℝ) : ℂ) * (conj (a.1 χ (χ x)) * b.1 χ (χ x)) := by
    rw [map_mul, conj_conj]
    have : d * conj d = ((‖d‖ ^ 2 : ℝ) : ℂ) := by rw [mul_conj']; push_cast; rfl
    rw [← this]; ring
  rw [h1, im_ofReal_mul]
  field_simp

theorem wedge_continuous [IsManifold 𝓘(ℂ) ω X] (h : SurfMetric X) (a b : closedForms X) :
    Continuous (wedge h a b) := by
  refine continuous_of_forall_chart fun x => ⟨chartAt ℂ x, mem_chart_source ℂ x, continuousOn_of_chart ?_⟩
  set c := chartAt ℂ x with hc
  have hch : HolChart c := holChart_chartAt x
  have h1 : ContinuousOn (fun z => 4 * (conj (a.1 c z) * b.1 c z).im / h.dens c z) c.target := by
    refine ContinuousOn.div ?_ (h.smooth c hch).continuousOn fun z hz => (h.pos c hch z hz).ne'
    exact continuousOn_const.mul (Complex.continuous_im.comp_continuousOn
      ((Complex.continuous_conj.comp_continuousOn (a.2.1 c hch).continuousOn).mul (b.2.1 c hch).continuousOn))
  refine h1.congr fun z hz => ?_
  have h2 := wedge_chart h hch (c.map_target hz) a b
  rwa [c.right_inv hz] at h2

end Wedge

section Pairing

variable (R : RefSurface)

theorem wedge_integrable (a b : closedForms R.X) : Integrable (wedge R.h a b) R.area := by
  have : IsFiniteMeasure R.area := R.h.finite_area R.isArea
  exact (wedge_continuous R.h a b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem pairing_add_left (a a' b : closedForms R.X) :
    pairing R.h R.area (a + a') b = pairing R.h R.area a b + pairing R.h R.area a' b := by
  rw [pairing, pairing, pairing, ← integral_add (wedge_integrable R a b) (wedge_integrable R a' b)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => wedge_add_left R.h a a' b x)

theorem pairing_smul_left (r : ℝ) (a b : closedForms R.X) :
    pairing R.h R.area (r • a) b = r * pairing R.h R.area a b := by
  rw [pairing, pairing, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => wedge_smul_left R.h r a b x)

theorem pairing_swap (a b : closedForms R.X) : pairing R.h R.area b a = -pairing R.h R.area a b := by
  rw [pairing, pairing, ← integral_neg]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => wedge_swap R.h a b x)

theorem pairing_self (a : closedForms R.X) : pairing R.h R.area a a = 0 := by
  have := pairing_swap R a a
  linarith

theorem pairing_add_right (a b b' : closedForms R.X) :
    pairing R.h R.area a (b + b') = pairing R.h R.area a b + pairing R.h R.area a b' := by
  rw [pairing_swap R (b + b') a, pairing_add_left, pairing_swap R a b, pairing_swap R a b']
  ring

theorem pairing_sum_left {ι : Type} (s : Finset ι) (a : ι → closedForms R.X) (b : closedForms R.X) :
    pairing R.h R.area (∑ i ∈ s, a i) b = ∑ i ∈ s, pairing R.h R.area (a i) b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := pairing_smul_left R 0 0 b
    rw [zero_smul, zero_mul] at h
    simpa using h
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, pairing_add_left, ih]

end Pairing

/-! ### Exact forms -/

section Exact

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The form `df`. -/
def dForm {f : X → ℝ} (hf : SmoothFun f) : closedForms X :=
  ⟨fun χ => dbarC (fun ζ => (f (χ.symm ζ) : ℂ)), by
    refine ⟨fun χ hχ => ?_, fun χ χ' hχ hχ' x hx => ?_, fun χ hχ z hz => ?_⟩
    · exact contDiffOn_dbarC χ.open_target (ofRealCLM.contDiff.comp_contDiffOn (hf χ hχ))
    · exact (dbarC_change hf hχ hχ' hx.1 hx.2).trans (mul_comm _ _)
    · have h3 : ContDiffAt ℝ 2 (fun ζ => f (χ.symm ζ)) z := (hf.contDiffAt hχ hz).of_le (by simp)
      have h4 := laplacian_eq_dC_dbarC (contDiffAt_ofReal h3)
      rw [← laplacian_ofReal h3] at h4
      have h5 := congrArg Complex.im h4
      have h6 : (4 * dC (dbarC fun ζ => (f (χ.symm ζ) : ℂ)) z).im =
          4 * (dC (dbarC fun ζ => (f (χ.symm ζ) : ℂ)) z).im := by
        rw [Complex.mul_im]; norm_num
      rw [ofReal_im, h6] at h5
      change (dC (dbarC fun ζ => (f (χ.symm ζ) : ℂ)) z).im = 0
      linarith⟩

theorem dForm_isDiff {f : X → ℝ} (hf : SmoothFun f) : IsDiff (dForm hf) f :=
  ⟨hf, fun _ _ _ _ => rfl⟩

theorem differentiableAt_coe {f : X → ℝ} (hf : SmoothFun f) {χ : OpenPartialHomeomorph X ℂ}
    (hχ : HolChart χ) {z : ℂ} (hz : z ∈ χ.target) :
    DifferentiableAt ℝ (fun ζ => (f (χ.symm ζ) : ℂ)) z :=
  (contDiffAt_ofReal ((hf.contDiffAt hχ hz).of_le (m := 1) (n := ∞) (by simp))).differentiableAt one_ne_zero

theorem isDiff_zero : IsDiff (0 : closedForms X) fun _ => 0 := by
  refine ⟨fun χ _ => contDiffOn_const, fun χ _ z _ => ?_⟩
  have h : (0 : closedForms X).1 χ z = 0 := rfl
  rw [h, dbarC_const]

theorem isDiff_add {a b : closedForms X} {f g : X → ℝ} (ha : IsDiff a f) (hb : IsDiff b g) :
    IsDiff (a + b) fun x => f x + g x := by
  refine ⟨fun χ hχ => (ha.1 χ hχ).add (hb.1 χ hχ), fun χ hχ z hz => ?_⟩
  have h1 : (a + b).1 χ z = a.1 χ z + b.1 χ z := rfl
  rw [h1, ha.2 χ hχ z hz, hb.2 χ hχ z hz,
    ← dbarC_add (differentiableAt_coe ha.1 hχ hz) (differentiableAt_coe hb.1 hχ hz)]
  congr 1
  funext ζ
  push_cast
  rfl

theorem isDiff_smul {a : closedForms X} {f : X → ℝ} (ha : IsDiff a f) (r : ℝ) :
    IsDiff (r • a) fun x => r * f x := by
  refine ⟨fun χ hχ => contDiffOn_const.mul (ha.1 χ hχ), fun χ hχ z hz => ?_⟩
  have h1 : (r • a).1 χ z = (r : ℂ) * a.1 χ z := Complex.real_smul
  have h2 := dbarC_mul (F := fun _ => (r : ℂ)) (differentiableAt_const _) (differentiableAt_coe ha.1 hχ hz)
  rw [dbarC_const] at h2
  rw [h1, ha.2 χ hχ z hz]
  have h3 : (fun ζ => ((r * f (χ.symm ζ) : ℝ) : ℂ)) = fun ζ => (r : ℂ) * (f (χ.symm ζ) : ℂ) := by
    funext ζ; push_cast; rfl
  rw [h3, h2]
  ring

theorem isDiff_sum {ι : Type} (s : Finset ι) {a : ι → closedForms X} {f : ι → X → ℝ}
    (h : ∀ i ∈ s, IsDiff (a i) (f i)) : IsDiff (∑ i ∈ s, a i) fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isDiff_zero (X := X)
  | insert i s hi ih =>
    have h1 := isDiff_add (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi] using h1

theorem isDiff_sub {a b : closedForms X} {f g : X → ℝ} (ha : IsDiff a f) (hb : IsDiff b g) :
    IsDiff (a - b) fun x => f x - g x := by
  have h := isDiff_add ha (isDiff_smul hb (-1))
  have h1 : a + (-1 : ℝ) • b = a - b := by module
  rw [h1] at h
  convert h using 2 with x
  ring

/-- Where the function is constant the form vanishes. -/
theorem coef_zero {a : closedForms X} {f : X → ℝ} (ha : IsDiff a f) {x : X} (h0 : ∀ᶠ y in 𝓝 x, f y = 0)
    {χ : OpenPartialHomeomorph X ℂ} (hχ : HolChart χ) (hx : x ∈ χ.source) : a.1 χ (χ x) = 0 := by
  rw [ha.2 χ hχ _ (χ.map_source hx)]
  have h1 : Filter.Tendsto χ.symm (𝓝 (χ x)) (𝓝 x) := by
    have := χ.continuousAt_symm (χ.map_source hx)
    rwa [ContinuousAt, χ.left_inv hx] at this
  have h2 : (fun ζ => (f (χ.symm ζ) : ℂ)) =ᶠ[𝓝 (χ x)] fun _ => 0 := by
    filter_upwards [h1.eventually h0] with ζ hζ
    rw [hζ, ofReal_zero]
  rw [dbarC_congr h2, dbarC_const]

end Exact

/-! ### Stokes: the pairing of an exact form with a closed form vanishes -/

section Stokes

theorem integral_deriv_zero {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (v : ℂ) :
    Integrable (fun z => fderiv ℝ u z v) ∧ ∫ z, fderiv ℝ u z v = 0 := by
  have h1 : Continuous fun z => fderiv ℝ u z v :=
    (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have h2 : Integrable fun z => fderiv ℝ u z v :=
    h1.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v)
  refine ⟨h2, ?_⟩
  have h3 : Integrable u := hu.continuous.integrable_of_hasCompactSupport hc
  have h4 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure ℂ))
    (f := fun _ : ℂ => (1 : ℝ)) (g := u) (v := v) (by simp) (by simpa using h2) (by simpa using h3)
    (fun z _ => differentiableAt_const _) (fun z _ => hu.differentiable (by simp) z)
  simpa using h4

/-- A bump function times a function that is smooth near its support. -/
theorem cut_smooth {z₀ : ℂ} (β : ContDiffBump z₀) {T : Set ℂ} (hT : IsOpen T)
    (hβ : Metric.closedBall z₀ β.rOut ⊆ T) {q : ℂ → ℝ} (hq : ContDiffOn ℝ ∞ q T) :
    ContDiff ℝ ∞ (fun z => β z * q z) ∧ HasCompactSupport fun z => β z * q z := by
  have h0 : ∀ z ∉ Metric.closedBall z₀ β.rOut, β z = 0 := fun z hz =>
    β.zero_of_le_dist (not_le.1 fun h => hz (Metric.mem_closedBall.2 h)).le
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ T
    · exact β.contDiff.contDiffAt.mul (hq.contDiffAt (hT.mem_nhds hz))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds fun h => hz (hβ h)] with ζ hζ
      rw [h0 ζ hζ, zero_mul]
  · refine HasCompactSupport.intro (isCompact_closedBall z₀ β.rOut) fun z hz => ?_
    rw [h0 z hz, zero_mul]

/-- The integrand in one chart is a divergence. -/
theorem divergence {F : ℂ → ℝ} {b : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℝ F z)
    (hb : DifferentiableAt ℝ b z) (h0 : (dC b z).im = 0) :
    4 * (conj (dbarC (fun ζ => (F ζ : ℂ)) z) * b z).im =
      2 * (fderiv ℝ (fun ζ => F ζ * (b ζ).im) z 1 - fderiv ℝ (fun ζ => F ζ * (b ζ).re) z I) := by
  have h1 : HasFDerivAt (fun ζ => (F ζ : ℂ)) (ofRealCLM.comp (fderiv ℝ F z)) z :=
    ofRealCLM.hasFDerivAt.comp z hF.hasFDerivAt
  have h2 : HasFDerivAt (fun ζ => (b ζ).im) (imCLM.comp (fderiv ℝ b z)) z :=
    imCLM.hasFDerivAt.comp z hb.hasFDerivAt
  have h3 : HasFDerivAt (fun ζ => (b ζ).re) (reCLM.comp (fderiv ℝ b z)) z :=
    reCLM.hasFDerivAt.comp z hb.hasFDerivAt
  have h4 : (fderiv ℝ b z 1).im - (fderiv ℝ b z I).re = 0 := by
    have h5 : (dC b z).im = 1 / 2 * ((fderiv ℝ b z 1).im - (fderiv ℝ b z I).re) := by
      simp [dC, Complex.mul_im, Complex.mul_re]
    rw [h5] at h0
    linarith
  have h7 : HasFDerivAt (fun ζ => F ζ * (b ζ).im) _ z := hF.hasFDerivAt.mul h2
  have h8 : HasFDerivAt (fun ζ => F ζ * (b ζ).re) _ z := hF.hasFDerivAt.mul h3
  rw [dbarC, h1.fderiv, h7.fderiv, h8.fderiv]
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, ofRealCLM_apply, imCLM_apply,
    reCLM_apply, smul_eq_mul]
  have h6 : (conj (1 / 2 * ((fderiv ℝ F z 1 : ℂ) + I * (fderiv ℝ F z I : ℂ))) * b z).im =
      1 / 2 * (fderiv ℝ F z 1 * (b z).im - fderiv ℝ F z I * (b z).re) := by
    simp [Complex.mul_im, Complex.mul_re]
    ring
  rw [h6]
  linear_combination -2 * F z * h4

variable (R : RefSurface)

theorem stokes_piece {χ : OpenPartialHomeomorph R.X ℂ} (hχ : HolChart χ) {z₀ : ℂ} (β : ContDiffBump z₀)
    (hβ : Metric.closedBall z₀ β.rOut ⊆ χ.target) {g : R.X → ℝ} (hg : SmoothFun g)
    {c : closedForms R.X} (hc : IsDiff c fun x => LaughlinSurface.ext χ β x * g x) (b : closedForms R.X) :
    pairing R.h R.area c b = 0 := by
  set K := Metric.closedBall z₀ β.rOut with hK
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hK' : IsClosed (χ.symm '' K) := (hKc.image_of_continuousOn (χ.continuousOn_symm.mono hβ)).isClosed
  have h0 : ∀ z ∉ K, β z = 0 := fun z hz =>
    β.zero_of_le_dist (not_le.1 fun h => hz (Metric.mem_closedBall.2 h)).le
  -- the density vanishes off the chart
  have hoff : ∀ x ∉ χ.source ∩ χ ⁻¹' χ.target, wedge R.h c b x = 0 := by
    intro x hx
    have hxs : x ∉ χ.source := fun h => hx ⟨h, χ.map_source h⟩
    have hxK : x ∉ χ.symm '' K := by
      rintro ⟨z, hz, rfl⟩
      exact hxs (χ.map_target (hβ hz))
    have hev : ∀ᶠ y in 𝓝 x, LaughlinSurface.ext χ β y * g y = 0 := by
      filter_upwards [hK'.isOpen_compl.mem_nhds hxK] with y hy
      unfold LaughlinSurface.ext
      split_ifs with h
      · rw [h0 _ fun hm => hy ⟨_, hm, χ.left_inv h⟩, zero_mul]
      · rw [zero_mul]
    have h1 := coef_zero hc hev (holChart_chartAt x) (mem_chart_source ℂ x)
    rw [wedge, h1]
    simp
  have e1 : pairing R.h R.area c b = ∫ x in χ.source ∩ χ ⁻¹' χ.target, wedge R.h c b x ∂R.area :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hoff).symm
  rw [e1, R.isArea.setIntegral_eq hχ χ.open_target subset_rfl (wedge_continuous R.h c b)]
  -- the coefficients of the forms in the chart
  have hgχ : ContDiffOn ℝ ∞ (fun z => g (χ.symm z)) χ.target := hg χ hχ
  have hbχ : ContDiffOn ℝ ∞ (b.1 χ) χ.target := b.2.1 χ hχ
  obtain ⟨u1, u2⟩ := cut_smooth β χ.open_target hβ (q := fun z => g (χ.symm z) * (b.1 χ z).im)
    (hgχ.mul (imCLM.contDiff.comp_contDiffOn hbχ))
  obtain ⟨v1, v2⟩ := cut_smooth β χ.open_target hβ (q := fun z => g (χ.symm z) * (b.1 χ z).re)
    (hgχ.mul (reCLM.contDiff.comp_contDiffOn hbχ))
  have e2 : ∀ z ∈ χ.target, R.h.dens χ z * wedge R.h c b (χ.symm z) =
      2 * (fderiv ℝ (fun z => β z * (g (χ.symm z) * (b.1 χ z).im)) z 1 -
        fderiv ℝ (fun z => β z * (g (χ.symm z) * (b.1 χ z).re)) z I) := by
    intro z hz
    have hn := χ.open_target.mem_nhds hz
    have hFd : DifferentiableAt ℝ (fun ζ => β ζ * g (χ.symm ζ)) z :=
      ((β.contDiff.contDiffAt (n := ∞)).mul (hgχ.contDiffAt hn)).differentiableAt (by simp)
    have hbd : DifferentiableAt ℝ (b.1 χ) z := (hbχ.contDiffAt hn).differentiableAt (by simp)
    have h1 := divergence hFd hbd (b.2.2.2 χ hχ z hz)
    have h2 := wedge_chart R.h hχ (χ.map_target hz) c b
    rw [χ.right_inv hz, hc.2 χ hχ z hz] at h2
    have h3 : (fun ζ => ((LaughlinSurface.ext χ β (χ.symm ζ) * g (χ.symm ζ) : ℝ) : ℂ)) =ᶠ[𝓝 z]
        fun ζ => ((β ζ * g (χ.symm ζ) : ℝ) : ℂ) := by
      filter_upwards [hn] with ζ hζ
      rw [ext_of_mem _ (χ.map_target hζ), χ.right_inv hζ]
    rw [dbarC_congr h3] at h2
    rw [h2, mul_div_cancel₀ _ (R.h.pos χ hχ z hz).ne', h1]
    simp only [mul_assoc]
  rw [setIntegral_congr_fun χ.open_target.measurableSet e2]
  have hoff' : ∀ z ∉ χ.target, 2 * (fderiv ℝ (fun z => β z * (g (χ.symm z) * (b.1 χ z).im)) z 1 -
        fderiv ℝ (fun z => β z * (g (χ.symm z) * (b.1 χ z).re)) z I) = 0 := by
    intro z hz
    have hzK : Kᶜ ∈ 𝓝 z := Metric.isClosed_closedBall.isOpen_compl.mem_nhds fun h => hz (hβ h)
    have h1 : ∀ q : ℂ → ℝ, fderiv ℝ (fun z => β z * q z) z = 0 := fun q => by
      have h2 : (fun z => β z * q z) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [hzK] with ζ hζ
        rw [h0 ζ hζ, zero_mul]
      rw [h2.fderiv_eq]
      simp
    rw [h1, h1]
    simp
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hoff', integral_const_mul,
    integral_sub (integral_deriv_zero u1 u2 1).1 (integral_deriv_zero v1 v2 I).1,
    (integral_deriv_zero u1 u2 1).2, (integral_deriv_zero v1 v2 I).2]
  simp

/-- **Stokes.** The integral of `df ∧ b` vanishes for a closed form `b`. -/
theorem pairing_exact {c : closedForms R.X} {f : R.X → ℝ} (hc : IsDiff c f) (b : closedForms R.X) :
    pairing R.h R.area c b = 0 := by
  classical
  have hr (p : R.X) : ∃ r > 0, Metric.closedBall (chartAt ℂ p p) (2 * r) ⊆ (chartAt ℂ p).target := by
    obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      ((chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p))
    exact ⟨r / 2, by positivity, by rwa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]⟩
  choose r hr0 hrt using hr
  let U : R.X → Set R.X := fun p =>
    (chartAt ℂ p).source ∩ chartAt ℂ p ⁻¹' Metric.ball (chartAt ℂ p p) (r p)
  have hU (p : R.X) : U p ∈ 𝓝 p := Filter.inter_mem (chart_source_mem_nhds ℂ p)
    (((chartAt ℂ p).continuousAt (mem_chart_source ℂ p)).preimage_mem_nhds
      (Metric.ball_mem_nhds _ (hr0 p)))
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover U hU
  let β : (p : R.X) → ContDiffBump (chartAt ℂ p p) := fun p =>
    ⟨r p, 2 * r p, hr0 p, by linarith [hr0 p]⟩
  let φ : R.X → R.X → ℝ := fun p => LaughlinSurface.ext (chartAt ℂ p) (β p)
  have hφ : ∀ p, SmoothFun (φ p) := fun p =>
    ext_smooth (holChart_chartAt p) (β p).contDiff (isCompact_closedBall _ _) (hrt p) fun z hz =>
      (β p).zero_of_le_dist (not_le.1 fun h => hz (Metric.mem_closedBall.2 h)).le
  have hφ0 : ∀ p x, 0 ≤ φ p x := fun p x => by
    simp only [φ, LaughlinSurface.ext]
    split_ifs
    · exact (β p).nonneg
    · exact le_rfl
  let S : R.X → ℝ := fun x => ∑ p ∈ t, φ p x
  have hS : ∀ x, S x ≠ 0 := fun x => by
    have hx : x ∈ ⋃ p ∈ t, U p := by rw [ht]; trivial
    simp only [mem_iUnion] at hx
    obtain ⟨p, hp, h1, h2⟩ := hx
    have h3 : φ p x = 1 := by
      simp only [φ]
      rw [ext_of_mem _ h1]
      exact (β p).one_of_mem_closedBall (Metric.ball_subset_closedBall h2)
    have h4 : φ p x ≤ S x := Finset.single_le_sum (f := fun p => φ p x) (fun q _ => hφ0 q x) hp
    rw [h3] at h4
    linarith
  have hg : SmoothFun fun x => f x / S x := fun χ hχ => by
    refine (hc.1 χ hχ).div ?_ fun z _ => hS _
    exact ContDiffOn.sum fun p _ => hφ p χ hχ
  have hF : ∀ p, SmoothFun fun x => φ p x * (f x / S x) := fun p χ hχ => (hφ p χ hχ).mul (hg χ hχ)
  have h1 := isDiff_sum t (a := fun p => dForm (hF p)) fun p _ => dForm_isDiff (hF p)
  have h2 : (fun x => ∑ p ∈ t, φ p x * (f x / S x)) = f := by
    funext x
    rw [← Finset.sum_mul]
    exact mul_div_cancel₀ _ (hS x)
  rw [h2] at h1
  have h3 : pairing R.h R.area c b = pairing R.h R.area (∑ p ∈ t, dForm (hF p)) b := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hx := mem_chart_target ℂ x
    simp only [wedge]
    rw [hc.2 _ (holChart_chartAt x) _ hx, h1.2 _ (holChart_chartAt x) _ hx]
  rw [h3, pairing_sum_left]
  exact Finset.sum_eq_zero fun p _ => stokes_piece R (holChart_chartAt p) (β p) (hrt p) hg (dForm_isDiff (hF p)) b

theorem pairing_exact_right {c : closedForms R.X} {f : R.X → ℝ} (hc : IsDiff c f) (b : closedForms R.X) :
    pairing R.h R.area b c = 0 := by
  rw [pairing_swap, pairing_exact R hc, neg_zero]

end Stokes

/-! ### Properties of all large lines -/

section Even

variable {R : RefSurface} {A : ℝ} {k : ℕ}
  {p q : ∀ (M : MagLine R A) (N : ℕ) (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [CompleteSpace F] (_ : FockRep M.Space F) (_ : closedForms R.X) (_ : R.X →₀ ℕ), Prop}

theorem ev_all {ι : Type} [Fintype ι] {p : ι → ∀ (M : MagLine R A) (N : ℕ) (F : Type) [NormedAddCommGroup F]
      [InnerProductSpace ℂ F] [CompleteSpace F] (_ : FockRep M.Space F) (_ : closedForms R.X)
      (_ : R.X →₀ ℕ), Prop} (h : ∀ i, Eventually R A k (p i)) :
    Eventually R A k fun M N F _ _ _ W a D => ∀ i, p i M N F W a D := by
  choose L₀ H using h
  refine ⟨∑ i, |L₀ i|, fun M hM N hN F _ _ _ W a D hD i => H i M (le_trans ?_ hM) N hN F W a D hD⟩
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |L₀ i|) (fun j _ => abs_nonneg _)
    (Finset.mem_univ i))

theorem ev_and (h : Eventually R A k p) (h' : Eventually R A k q) :
    Eventually R A k fun M N F _ _ _ W a D => p M N F W a D ∧ q M N F W a D := by
  obtain ⟨L₁, H₁⟩ := h
  obtain ⟨L₂, H₂⟩ := h'
  exact ⟨max L₁ L₂, fun M hM N hN F _ _ _ W a D hD =>
    ⟨H₁ M ((le_max_left _ _).trans hM) N hN F W a D hD, H₂ M ((le_max_right _ _).trans hM) N hN F W a D hD⟩⟩

/-- At large `L` we may assume that `L` and `N` are large, and that a property holds at every flux. -/
theorem ev_mono (h : Eventually R A k p) (L₁ : ℝ)
    (H : ∀ (M : MagLine R A) (N : ℕ) (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [CompleteSpace F] (W : FockRep M.Space F) (a : closedForms R.X) (D : R.X →₀ ℕ), L₁ ≤ M.L → 1 ≤ M.L →
        M.Filled N k → D.degree = k → (∀ a', p M N F W a' D) → q M N F W a D) : Eventually R A k q := by
  obtain ⟨L₀, H₀⟩ := h
  refine ⟨max L₀ (max L₁ 1), fun M hM N hN F _ _ _ W a D hD => ?_⟩
  have h1 := (le_max_right L₀ (max L₁ 1)).trans hM
  exact H M N F W a D ((le_max_left _ _).trans h1) ((le_max_right _ _).trans h1) hN hD
    fun a' => H₀ M ((le_max_left _ _).trans hM) N hN F W a' D hD

theorem ev_true : Eventually R A k fun _ _ _ _ _ _ _ _ _ => True :=
  ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩

/-- The number of electrons is large. -/
theorem large_N (M : MagLine R A) {N : ℕ} (hN : M.Filled N k) (hL : (k : ℝ) + 9 * R.g + 9 ≤ M.L) :
    2 * (R.g : ℤ) - 1 < N := by
  have h5 : M.L ^ 2 = 3 * ((N : ℝ) + R.g - 1) + k := hN
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hg : (0 : ℝ) ≤ R.g := (R.g).cast_nonneg
  have h6 : ((k : ℝ) + 9 * R.g + 9) ^ 2 ≤ M.L ^ 2 := by gcongr
  rw [h5] at h6
  have h7 : (2 : ℝ) * R.g < N := by nlinarith [mul_nonneg hk hg]
  have h8 : 2 * R.g < N := by exact_mod_cast h7
  omega

end Even

/-! ### Smooth families of ground projections -/

section Families

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] {M : LineData X}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (W : FockRep M.Space F)
  (N : ℕ) (a : closedForms X) (D : X →₀ ℕ)

theorem P_proj : IsStarProjection (M.P W a D N) := isStarProjection_starProjection

theorem P_mul_P : M.P W a D N * M.P W a D N = M.P W a D N := (P_proj W N a D).isIdempotentElem.eq

theorem P_symm : IsSelfAdjoint (M.P W a D N) := (P_proj W N a D).isSelfAdjoint

theorem norm_P_le : ‖M.P W a D N‖ ≤ 1 := Submodule.starProjection_norm_le _

theorem P_chernAt (b b' : closedForms X) : M.P W a D N * M.chernAt W N a D b b' = M.chernAt W N a D b b' ∧
    M.chernAt W N a D b b' * M.P W a D N = M.chernAt W N a D b b' := by
  have h0 : (fun t : ℝ × ℝ => M.P W (a + t.1 • b + t.2 • b') D N) 0 = M.P W a D N := by simp
  have h : ∀ (Φ : ℝ × ℝ → F →L[ℂ] F) (P : F →L[ℂ] F), Φ 0 = P → P * P = P →
      P * chern Φ 0 (1, 0) (0, 1) = chern Φ 0 (1, 0) (0, 1) ∧
        chern Φ 0 (1, 0) (0, 1) * P = chern Φ 0 (1, 0) (0, 1) := fun Φ P h hP => by
    subst h
    exact mul_chern 0 hP _ _
  exact h _ _ h0 (P_mul_P W N a D)

theorem chernAt_symm (b b' : closedForms X) : IsSelfAdjoint (M.chernAt W N a D b b') :=
  chern_symm (Φ := fun t : ℝ × ℝ => M.P W (a + t.1 • b + t.2 • b') D N) 0 (fun _ => P_symm W N _ D) _ _

/-- The curvature in a family of fluxes with linear coordinates. -/
theorem chernAt_family {ι : Type} [Fintype ι] (B : ι → closedForms X) (t₀ u v : ι → ℝ)
    (h : DifferentiableAt ℝ (fun t : ι → ℝ => M.P W (a + ∑ i, t i • B i) D N) t₀) :
    M.chernAt W N (a + ∑ i, t₀ i • B i) D (∑ i, u i • B i) (∑ i, v i • B i) =
      chern (fun t : ι → ℝ => M.P W (a + ∑ i, t i • B i) D N) t₀ u v := by
  let ℓ : ℝ × ℝ →L[ℝ] ι → ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight u + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v
  have hℓ : ∀ p, ℓ p = p.1 • u + p.2 • v := fun p => by simp [ℓ]
  have hfun : (fun p : ℝ × ℝ => M.P W (a + ∑ i, t₀ i • B i + p.1 • ∑ i, u i • B i + p.2 • ∑ i, v i • B i) D N) =
      fun p => (fun t : ι → ℝ => M.P W (a + ∑ i, t i • B i) D N) (t₀ + ℓ p) := by
    funext p
    have h1 : ∑ i, (t₀ + ℓ p) i • B i = ∑ i, t₀ i • B i + (p.1 • ∑ i, u i • B i + p.2 • ∑ i, v i • B i) := by
      simp only [hℓ, Finset.smul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        add_smul, mul_smul]
    simp only [h1, add_assoc]
  have h0 : t₀ + ℓ 0 = t₀ := by rw [map_zero, add_zero]
  have h2 := chern_comp (Φ := fun t : ι → ℝ => M.P W (a + ∑ i, t i • B i) D N) ℓ 0 t₀ (by rwa [h0])
    (1, 0) (0, 1)
  rw [h0] at h2
  rw [LineData.chernAt, hfun, h2]
  congr 1 <;> simp [hℓ]

end Families

theorem exists_divisor {X : Type} (k : ℕ) : ∀ D : X →₀ ℕ, D.degree = k → ∃ z : Fin k → X, divisor z = D := by
  classical
  induction k with
  | zero =>
    intro D hD
    refine ⟨Fin.elim0, ?_⟩
    rw [(Finsupp.degree_eq_zero_iff D).1 hD]
    simp [divisor]
  | succ k ih =>
    intro D hD
    have h0 : D ≠ 0 := fun h => by simp [h] at hD
    obtain ⟨x, hx⟩ := Finsupp.ne_iff.1 h0
    have hle : Finsupp.single x 1 ≤ D := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hx)
    have h1 : Finsupp.single x 1 + (D - Finsupp.single x 1) = D := add_tsub_cancel_of_le hle
    obtain ⟨z, hz⟩ := ih (D - Finsupp.single x 1) (by
      have h2 := congrArg Finsupp.degree h1
      rw [map_add, hD, Finsupp.degree_single] at h2
      omega)
    refine ⟨Fin.cons x z, ?_⟩
    rw [← h1, ← hz]
    simp [divisor, Fin.sum_univ_succ]

section Gap

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {S : Submodule ℂ F} {H P H' P' : F →L[ℂ] F} {e δ : ℝ}

/-- An eigenvector with the lowest eigenvalue lies in the ground space. -/
theorem eq_of_eig (h : Gapped S H P e δ) (hδ : 0 < δ) {ψ : F} (hψ : ψ ∈ S) (hH : H ψ = (e : ℂ) • ψ) :
    P ψ = ψ := by
  have h1 : P (ψ - P ψ) = 0 := by rw [map_sub, Transport.proj_proj h.proj, sub_self]
  have h2 : H (ψ - P ψ) = (e : ℂ) • (ψ - P ψ) := by
    have h3 : H (P ψ) = (e : ℂ) • P ψ := congrArg (fun T : F →L[ℂ] F => T ψ) h.eig
    rw [map_sub, hH, h3, smul_sub]
  have h4 := h.gap (ψ - P ψ) (S.sub_mem hψ (h.sub ψ)) h1
  rw [h2, inner_smul_right, inner_self_eq_norm_sq_to_K] at h4
  have h5 : ((e : ℂ) * ((‖ψ - P ψ‖ : ℝ) : ℂ) ^ 2).re = e * ‖ψ - P ψ‖ ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h6 : (e + δ) * ‖ψ - P ψ‖ ^ 2 ≤ e * ‖ψ - P ψ‖ ^ 2 := by
    refine h4.trans_eq ?_
    exact h5
  have h7 : ‖ψ - P ψ‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖ψ - P ψ‖]
  have h8 : ‖ψ - P ψ‖ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h7 (sq_nonneg _))
  exact (sub_eq_zero.1 (norm_eq_zero.1 h8)).symm

/-- A unitary that intertwines two Hamiltonians intertwines the ground projections. -/
theorem intertwine (hδ : 0 < δ) (h : Gapped S H P e δ) (h' : Gapped S H' P' e δ) (Γ : F ≃ₗᵢ[ℂ] F)
    (hS : ∀ ψ, Γ ψ ∈ S ↔ ψ ∈ S) (hΓ : ∀ ψ, H' (Γ ψ) = Γ (H ψ)) (ψ : F) : P' (Γ ψ) = Γ (P ψ) := by
  have e1 : ∀ φ, P' (Γ (P φ)) = Γ (P φ) := fun φ => by
    refine eq_of_eig h' hδ ((hS _).2 (h.sub φ)) ?_
    have h3 : H (P φ) = (e : ℂ) • P φ := congrArg (fun T : F →L[ℂ] F => T φ) h.eig
    rw [hΓ, h3, map_smul]
  have e2 : ∀ φ, P (Γ.symm (P' φ)) = Γ.symm (P' φ) := fun φ => by
    refine eq_of_eig h hδ ((hS _).1 (by rw [Γ.apply_symm_apply]; exact h'.sub φ)) ?_
    have h3 : H' (P' φ) = (e : ℂ) • P' φ := congrArg (fun T : F →L[ℂ] F => T φ) h'.eig
    have h4 := hΓ (Γ.symm (P' φ))
    rw [Γ.apply_symm_apply, h3] at h4
    rw [← Γ.symm_apply_apply (H (Γ.symm (P' φ))), ← h4, map_smul]
  have e3 : P' (Γ (ψ - P ψ)) = 0 := by
    refine ext_inner_left ℂ fun φ => ?_
    have h5 : ⟪φ, P' (Γ (ψ - P ψ))⟫_ℂ = ⟪P' φ, Γ (ψ - P ψ)⟫_ℂ := (h'.proj.isSelfAdjoint.isSymmetric φ _).symm
    have h6 : ⟪Γ.symm (P' φ), ψ - P ψ⟫_ℂ = ⟪P' φ, Γ (ψ - P ψ)⟫_ℂ := by
      rw [← Γ.inner_map_map, Γ.apply_symm_apply]
    have h7 : ⟪P (Γ.symm (P' φ)), ψ - P ψ⟫_ℂ = ⟪Γ.symm (P' φ), P (ψ - P ψ)⟫_ℂ :=
      h.proj.isSelfAdjoint.isSymmetric _ _
    rw [h5, ← h6, ← e2, h7, map_sub, Transport.proj_proj h.proj, sub_self, inner_zero_right,
      inner_zero_right]
  rw [map_sub, map_sub, e1] at e3
  exact sub_eq_zero.1 e3

end Gap

variable (F2 : DbarL2Estimate) (R : RefSurface) (A : ℝ) (k : ℕ)

include F2 in
/-- The ground projections are smooth in every family of fluxes with finitely many parameters. -/
theorem smooth_family {n : ℕ} (B : Fin n → closedForms R.X) : Eventually R A k fun M N F _ _ _ W a D =>
    ContDiff ℝ ∞ fun t : Fin n → ℝ => M.P W (a + ∑ i, t i • B i) D N := by
  obtain ⟨κ, hκ, Hnet⟩ := exists_surfNet A
  obtain ⟨δ, L₂, C', hδ, hL₂, Hham⟩ := exists_localHam F2 R A κ k _ B
  refine ⟨L₂, ?_⟩
  intro M hM N _ F _ _ _ W a D hD
  obtain ⟨net⟩ := Hnet R M (hL₂.trans hM) F W
  obtain ⟨z, rfl⟩ := exists_divisor k D hD
  obtain ⟨H⟩ := Hham M hM F W net
  exact P_contDiff F2 R A κ k _ B hδ H a z N

include F2 in
/-- Two fluxes that differ by an exact form have ground projections that are conjugate by the gauge
transformation. -/
theorem gauge_family : Eventually R A k fun M N F _ _ _ W a D => ∀ (c : closedForms R.X) (f : R.X → ℝ)
    (V : M.Space ≃ₗᵢ[ℂ] M.Space) (Γ : F ≃ₗᵢ[ℂ] F), IsDiff c f →
      M.IsMul (fun x => exp (2 * Real.pi * I * f x)) V → W.IsLift V Γ → ∀ ψ,
        M.P W (a + c) D N (Γ ψ) = Γ (M.P W a D N ψ) := by
  obtain ⟨κ, hκ, Hnet⟩ := exists_surfNet A
  obtain ⟨δ, L₂, C', hδ, hL₂, Hham⟩ := exists_localHam F2 R A κ k 0 Fin.elim0
  refine ⟨L₂, ?_⟩
  intro M hM N _ F _ _ _ W a D hD c f V Γ hc hV hΓ ψ
  obtain ⟨net⟩ := Hnet R M (hL₂.trans hM) F W
  obtain ⟨z, rfl⟩ := exists_divisor k D hD
  obtain ⟨H⟩ := Hham M hM F W net
  refine intertwine hδ (H.gapped a z N) (H.gapped (a + c) z N) Γ (fun φ => ?_) (fun φ => ?_) ψ
  · exact FockRep.IsLift.sector W hΓ N φ
  · simp only [_root_.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun x _ => H.gauge a c f V Γ hc hV hΓ z x φ

include F2 in
/-- The curvature is additive and homogeneous in the first form, at all large lines. -/
theorem chernAt_linear (b₁ b₂ b' : closedForms R.X) (r : ℝ) : Eventually R A k fun M N F _ _ _ W a D =>
    M.chernAt W N a D (b₁ + b₂) b' = M.chernAt W N a D b₁ b' + M.chernAt W N a D b₂ b' ∧
    M.chernAt W N a D (r • b₁) b' = (r : ℂ) • M.chernAt W N a D b₁ b' ∧
    M.chernAt W N a D b' b₁ = -M.chernAt W N a D b₁ b' := by
  refine ev_mono (smooth_family F2 R A k ![b₁, b₂, b']) 0 ?_
  intro M N F _ _ _ W a D _ _ _ _ H
  have h (u v : Fin 3 → ℝ) := chernAt_family W N a D ![b₁, b₂, b'] 0 u v ((H a).differentiable (by simp) 0)
  have e0 : a + ∑ i, (0 : Fin 3 → ℝ) i • (![b₁, b₂, b'] : Fin 3 → closedForms R.X) i = a := by simp
  rw [e0] at h
  have f1 : ∑ i, (![1, 0, 0] : Fin 3 → ℝ) i • (![b₁, b₂, b'] : Fin 3 → closedForms R.X) i = b₁ := by
    simp [Fin.sum_univ_three]
  have f2 : ∑ i, (![0, 1, 0] : Fin 3 → ℝ) i • (![b₁, b₂, b'] : Fin 3 → closedForms R.X) i = b₂ := by
    simp [Fin.sum_univ_three]
  have f3 : ∑ i, (![0, 0, 1] : Fin 3 → ℝ) i • (![b₁, b₂, b'] : Fin 3 → closedForms R.X) i = b' := by
    simp [Fin.sum_univ_three]
  have f4 : ∑ i, (![1, 0, 0] + ![0, 1, 0] : Fin 3 → ℝ) i •
      (![b₁, b₂, b'] : Fin 3 → closedForms R.X) i = b₁ + b₂ := by
    simp [Fin.sum_univ_three]
  have f5 : ∑ i, (r • ![1, 0, 0] : Fin 3 → ℝ) i •
      (![b₁, b₂, b'] : Fin 3 → closedForms R.X) i = r • b₁ := by
    simp [Fin.sum_univ_three]
  have g1 := h ![1, 0, 0] ![0, 0, 1]
  have g2 := h ![0, 1, 0] ![0, 0, 1]
  have g3 := h (![1, 0, 0] + ![0, 1, 0]) ![0, 0, 1]
  have g4 := h (r • ![1, 0, 0]) ![0, 0, 1]
  have g5 := h ![0, 0, 1] ![1, 0, 0]
  rw [f1, f3] at g1
  rw [f2, f3] at g2
  rw [f4, f3, chern_add_left, ← g1, ← g2] at g3
  rw [f5, f3, chern_smul_left, ← g1] at g4
  rw [f3, f1, chern_swap, ← g1] at g5
  exact ⟨g3, g4, g5⟩

/-! ### A change of the basis by exact forms -/

section Basis

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {a b : closedForms X} {G G' : X → ℂ}

theorem gauge_mul (h : IsGauge a G) (h' : IsGauge b G') : IsGauge (a + b) fun x => G x * G' x := by
  refine ⟨fun x => by rw [norm_mul, h.1, h'.1, one_mul], fun χ hχ => (h.2.1 χ hχ).mul (h'.2.1 χ hχ),
    fun χ hχ z hz => ?_⟩
  have h0 : DifferentiableAt ℝ (fun ζ => G (χ.symm ζ)) z :=
    ((h.2.1 χ hχ).contDiffAt (χ.open_target.mem_nhds hz)).differentiableAt (by simp)
  have h0' : DifferentiableAt ℝ (fun ζ => G' (χ.symm ζ)) z :=
    ((h'.2.1 χ hχ).contDiffAt (χ.open_target.mem_nhds hz)).differentiableAt (by simp)
  have h1 := dbarC_mul h0 h0'
  have h2 : (a + b).1 χ z = a.1 χ z + b.1 χ z := rfl
  rw [h1, h.2.2 χ hχ z hz, h'.2.2 χ hχ z hz, h2]
  ring

theorem gauge_diff {f : X → ℝ} (h : IsDiff a f) : IsGauge a fun x => Twist.e (f x) := by
  refine ⟨fun x => Twist.norm_e _, fun χ hχ => Twist.contDiff_e.comp_contDiffOn (h.1 χ hχ),
    fun χ hχ z hz => ?_⟩
  have h1 : DifferentiableAt ℝ (fun ζ => f (χ.symm ζ)) z :=
    ((h.1 χ hχ).contDiffAt (χ.open_target.mem_nhds hz)).differentiableAt (by simp)
  rw [Twist.dbarC_e h1, h.2 χ hχ z hz]

variable (R : RefSurface) {c : Fin R.g ⊕ Fin R.g → closedForms R.X} {f : Fin R.g ⊕ Fin R.g → R.X → ℝ}

theorem pairing_shift (hc : ∀ l, IsDiff (c l) (f l)) (l l' : Fin R.g ⊕ Fin R.g) :
    pairing R.h R.area (R.basis.e l + c l) (R.basis.e l' + c l') =
      pairing R.h R.area (R.basis.e l) (R.basis.e l') := by
  rw [pairing_add_left, pairing_exact R (hc l), pairing_add_right, pairing_exact_right R (hc l')]
  ring

/-- The basis with the forms `e l + c l`, for exact forms `c l`. -/
def newBasis (hc : ∀ l, IsDiff (c l) (f l)) : SympBasis R.h R.area R.g where
  e l := R.basis.e l + c l
  ab i j := (pairing_shift R hc _ _).trans (R.basis.ab i j)
  aa i j := (pairing_shift R hc _ _).trans (R.basis.aa i j)
  bb i j := (pairing_shift R hc _ _).trans (R.basis.bb i j)
  G l x := R.basis.G l x * Twist.e (f l x)
  gauge l := gauge_mul (R.basis.gauge l) (gauge_diff (hc l))
  span b := by
    obtain ⟨t, u, hu⟩ := R.basis.span b
    have h1 := isDiff_sub hu (isDiff_sum Finset.univ fun l _ => isDiff_smul (hc l) (t l))
    refine ⟨t, fun x => u x - ∑ l, t l * f l x, ?_⟩
    have h2 : b - ∑ l, t l • (R.basis.e l + c l) = b - ∑ l, t l • R.basis.e l - ∑ l, t l • c l := by
      simp only [smul_add, Finset.sum_add_distrib]
      abel
    rw [h2]
    exact h1

/-- The surface with the new basis. -/
@[reducible] def rebase (hc : ∀ l, IsDiff (c l) (f l)) : RefSurface where
  X := R.X
  h := R.h
  area := R.area
  isArea := R.isArea
  area_eq := R.area_eq
  g := R.g
  basis := newBasis R hc

/-- The same line on the surface with the new basis. -/
@[reducible] def rebaseLine {A : ℝ} (hc : ∀ l, IsDiff (c l) (f l)) (M : MagLine R A) :
    MagLine (rebase R hc) A where
  toLineData := M.toLineData
  h := M.h
  area := M.area
  isArea := M.isArea
  area_eq := M.area_eq
  geom := M.geom
  cmp := M.cmp
  L := M.L
  L_pos := M.L_pos
  curv := M.curv
  ν_eq := M.ν_eq

end Basis

/-! ### Two exact forms in rank one -/

section RankOne

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- If the ranges of the projections `Φ (s, t)` are the lines through `Γ s (Γ' t ψ)` for two families of
unitaries that commute, the curvature at the origin vanishes: the product of the four projections around the
square with the corners `0`, `(0, t)`, `(s, t)`, `(s, 0)` has a real expectation value. -/
theorem rank_one_flat {Φ : ℝ × ℝ → F →L[ℂ] F} (hΦ : ContDiff ℝ ∞ Φ) (hP : ∀ q, IsStarProjection (Φ q))
    {Γ Γ' : ℝ → F ≃ₗᵢ[ℂ] F} (hc : ∀ s t v, Γ s (Γ' t v) = Γ' t (Γ s v)) {ψ : F}
    (h0 : ∀ v, Φ 0 v = ⟪ψ, v⟫_ℂ • ψ) (hψ : ⟪ψ, ψ⟫_ℂ = 1) (hΓ0 : ∀ v, Γ 0 v = v) (hΓ0' : ∀ v, Γ' 0 v = v)
    (hcov : ∀ s t v, Φ (s, t) (Γ s (Γ' t v)) = Γ s (Γ' t (Φ 0 v))) :
    ⟪ψ, chern Φ 0 (1, 0) (0, 1) ψ⟫_ℂ = 0 := by
  -- the projection at `(s, t)`
  have hform : ∀ s t v, Φ (s, t) v = ⟪Γ s (Γ' t ψ), v⟫_ℂ • Γ s (Γ' t ψ) := by
    intro s t v
    have h1 : v = Γ s (Γ' t ((Γ' t).symm ((Γ s).symm v))) := by simp
    conv_lhs => rw [h1]
    rw [hcov, h0, map_smul, map_smul]
    congr 1
    conv_rhs => rw [h1]
    rw [LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map]
  have hsa : ∀ q (x y : F), ⟪Φ q x, y⟫_ℂ = ⟪x, Φ q y⟫_ℂ := fun q x y => (hP q).isSelfAdjoint.isSymmetric x y
  -- the product around the square
  have hw : ∀ s t, (⟪ψ, Φ (s, 0) (Φ (s, t) (Φ (0, t) ψ))⟫_ℂ).im = 0 := by
    intro s t
    have e1 : ⟪Γ s (Γ' t ψ), Γ' t ψ⟫_ℂ = ⟪Γ s ψ, ψ⟫_ℂ := by rw [hc, LinearIsometryEquiv.inner_map_map]
    have e2 : ⟪Γ s ψ, Γ s (Γ' t ψ)⟫_ℂ = ⟪ψ, Γ' t ψ⟫_ℂ := LinearIsometryEquiv.inner_map_map _ _ _
    rw [hform 0 t, hΓ0, map_smul, map_smul, hform s t, map_smul, hform s 0, hΓ0', inner_smul_right,
      inner_smul_right, inner_smul_right, e1, e2]
    have e3 : ⟪ψ, Γ' t ψ⟫_ℂ = conj ⟪Γ' t ψ, ψ⟫_ℂ := (inner_conj_symm _ _).symm
    have e4 : ⟪ψ, Γ s ψ⟫_ℂ = conj ⟪Γ s ψ, ψ⟫_ℂ := (inner_conj_symm _ _).symm
    rw [e3, e4]
    have e5 : ⟪Γ' t ψ, ψ⟫_ℂ * (⟪Γ s ψ, ψ⟫_ℂ * (conj ⟪Γ' t ψ, ψ⟫_ℂ * conj ⟪Γ s ψ, ψ⟫_ℂ)) =
        ((‖⟪Γ' t ψ, ψ⟫_ℂ‖ ^ 2 * ‖⟪Γ s ψ, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      rw [← mul_conj', ← mul_conj']
      ring
    rw [e5, ofReal_im]
  have hd : Differentiable ℝ Φ := hΦ.differentiable (by simp)
  have hψ0 : Φ 0 ψ = ψ := by rw [h0, hψ, one_smul]
  have hs : ∀ s t, HasDerivAt (fun s => Φ (s, t)) (fderiv ℝ Φ (s, t) (1, 0)) s := fun s t =>
    Transport.hasDerivAt_fst hd s t
  have ht : ∀ s t, HasDerivAt (fun t => Φ (s, t)) (fderiv ℝ Φ (s, t) (0, 1)) t := fun s t =>
    Transport.hasDerivAt_snd hd s t
  -- a derivative of a function with real values
  have him : ∀ {g : ℝ → ℂ} {g' : ℂ} {s : ℝ}, HasDerivAt g g' s → (∀ s, (g s).im = 0) → g'.im = 0 := by
    intro g g' s hg h
    have h1 : HasDerivAt (fun s => (g s).im) g'.im s := imCLM.hasFDerivAt.comp_hasDerivAt s hg
    have h2 : (fun s => (g s).im) = fun _ => 0 := funext h
    rw [h2] at h1
    exact h1.unique (hasDerivAt_const s 0)
  have hap : ∀ {T : ℝ → F →L[ℂ] F} {T' : F →L[ℂ] F} {x : ℝ → F} {x' : F} {t : ℝ}, HasDerivAt T T' t →
      HasDerivAt x x' t → HasDerivAt (fun t => T t (x t)) (T' (x t) + T t x') t :=
    fun h h' => Transport.hasDerivAt_apply h h'
  have hin : ∀ {x : ℝ → F} {x' : F} {t : ℝ}, HasDerivAt x x' t → HasDerivAt (fun t => ⟪ψ, x t⟫_ℂ) ⟪ψ, x'⟫_ℂ t :=
    fun h => ((innerSL ℂ ψ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _ h
  set S := fderiv ℝ Φ 0 (1, 0) with hS
  set T := fderiv ℝ Φ 0 (0, 1) with hT
  -- the first derivative in `s`
  have h1 : ∀ t, (⟪ψ, (S + fderiv ℝ Φ (0, t) (1, 0)) (Φ (0, t) ψ)⟫_ℂ).im = 0 := by
    intro t
    have h2 := hin (hap (hs 0 0) (hap (hs 0 t) (hasDerivAt_const (0 : ℝ) (Φ (0, t) ψ))))
    have h3 := him h2 fun s => hw s t
    have h4 : Φ (0, t) (Φ (0, t) ψ) = Φ (0, t) ψ := Transport.proj_proj (hP _) _
    have h5 : ((0 : ℝ), (0 : ℝ)) = 0 := rfl
    rw [h4, map_zero, add_zero, h5, ← hS, inner_add_right, ← hsa, hψ0, ← inner_add_right] at h3
    exact h3
  -- the second derivative
  have hA : ContDiff ℝ 1 fun q => fderiv ℝ Φ q (1, 0) :=
    Transport.contDiff_partial (hΦ.of_le (by simp)) (1, 0)
  have h2 : HasDerivAt (fun t : ℝ => S + fderiv ℝ Φ (0, t) (1, 0))
      (fderiv ℝ (fun q => fderiv ℝ Φ q (1, 0)) 0 (0, 1)) 0 :=
    (Transport.hasDerivAt_snd (hA.differentiable (by simp)) 0 0).const_add S
  have h3 := him (hin (hap h2 (hap (ht 0 0) (hasDerivAt_const (0 : ℝ) ψ)))) h1
  have h5 : ((0 : ℝ), (0 : ℝ)) = 0 := rfl
  have h6 : (⟪ψ, fderiv ℝ (fun q => fderiv ℝ Φ q (1, 0)) 0 (0, 1) ψ⟫_ℂ).im = 0 := by
    refine him (hin (hap (Transport.hasDerivAt_snd (hA.differentiable (by simp)) 0 0)
      (hasDerivAt_const (0 : ℝ) ψ)) |>.congr_deriv (by rw [map_zero, add_zero]; rfl)) fun t => ?_
    have h7 := fderiv_symm (0, t) (fun q => (hP q).isSelfAdjoint) (1, 0)
    have h8 := h7.isSymmetric ψ ψ
    have h9 : conj ⟪ψ, fderiv ℝ Φ (0, t) (1, 0) ψ⟫_ℂ = ⟪ψ, fderiv ℝ Φ (0, t) (1, 0) ψ⟫_ℂ := by
      rw [inner_conj_symm]
      exact h8
    exact conj_eq_iff_im.1 h9
  rw [h5, map_zero, add_zero, hψ0, ← hS, ← hT, inner_add_right, Complex.add_im, h6, zero_add, add_apply,
    inner_add_right, Complex.add_im] at h3
  have h7 : (⟪ψ, S (T ψ)⟫_ℂ).im = 0 := by linarith
  have hSs : ∀ x y : F, ⟪S x, y⟫_ℂ = ⟪x, S y⟫_ℂ := (fderiv_symm 0 (fun q => (hP q).isSelfAdjoint) (1, 0)).isSymmetric
  have hTs : ∀ x y : F, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ := (fderiv_symm 0 (fun q => (hP q).isSelfAdjoint) (0, 1)).isSymmetric
  have h8 : ⟪ψ, T (S ψ)⟫_ℂ = ⟪ψ, S (T ψ)⟫_ℂ := by
    rw [← hTs, ← inner_conj_symm, hSs]
    exact conj_eq_iff_im.2 h7
  have h9 : ⟪ψ, (Φ 0 * (S * T - T * S) * Φ 0) ψ⟫_ℂ = 0 := by
    change ⟪ψ, Φ 0 ((S * T - T * S) (Φ 0 ψ))⟫_ℂ = 0
    rw [← hsa, hψ0]
    change ⟪ψ, S (T ψ) - T (S ψ)⟫_ℂ = 0
    rw [inner_sub_right, h8, sub_self]
  rw [chern, curvature, smul_apply, inner_smul_right, h9, mul_zero]

end RankOne

/-! ### The trace on the ground spaces -/

section Ground

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] {M : LineData X}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (W : FockRep M.Space F)
  (N : ℕ) (D : X →₀ ℕ)

theorem ground_closure {a : closedForms X} {r : ℕ} (hr : 0 < r)
    (hG : Module.finrank ℂ (M.ground W a D N) = r) :
    FiniteDimensional ℂ (M.ground W a D N).topologicalClosure ∧
      Module.finrank ℂ (M.ground W a D N).topologicalClosure = r := by
  have hfin : FiniteDimensional ℂ (M.ground W a D N) := Module.finite_of_finrank_pos (by omega)
  have hcl : (M.ground W a D N).topologicalClosure = M.ground W a D N :=
    (Submodule.closed_of_finiteDimensional _).submodule_topologicalClosure_eq
  rw [hcl]
  exact ⟨hfin, hG⟩

theorem norm_tr_le {a : closedForms X} {r : ℕ} (hr : 0 < r) (hG : Module.finrank ℂ (M.ground W a D N) = r)
    (T : F →L[ℂ] F) : ‖M.tr W a D N T‖ ≤ r * ‖T‖ := by
  obtain ⟨h1, h2⟩ := ground_closure W N D hr hG
  have h3 := norm_trOn_le (M.ground W a D N).topologicalClosure T
  rwa [h2] at h3

/-- The trace is continuous along a family of ground spaces of constant dimension. -/
theorem tr_continuous {Y : Type} [TopologicalSpace Y] {b : Y → closedForms X} {T : Y → F →L[ℂ] F} {r : ℕ}
    (hr : 0 < r) (hG : ∀ y, Module.finrank ℂ (M.ground W (b y) D N) = r) (hT : Continuous T)
    (h : ∀ y, M.P W (b y) D N * T y = T y ∧ T y * M.P W (b y) D N = T y) :
    Continuous fun y => M.tr W (b y) D N (T y) := by
  rw [continuous_iff_continuousAt]
  intro y₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Filter.Tendsto (fun y => 2 * (r : ℝ) * ‖T y - T y₀‖) (𝓝 y₀) (𝓝 0) := by
    have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 (hT.tendsto y₀)).const_mul (2 * (r : ℝ))
    rwa [mul_zero] at h2
  refine squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_) h1
  obtain ⟨i1, i2⟩ := ground_closure W N D hr (hG y)
  obtain ⟨j1, j2⟩ := ground_closure W N D hr (hG y₀)
  exact norm_trOn_sub_le i2 j2 (h y).1 (h y).2 (h y₀).1 (h y₀).2

end Ground

/-! ### Means over the unit cube -/

theorem mean_close {ι : Type} [Fintype ι] {f : (ι → ℝ) → ℂ} (hf : Continuous f) {c v : ℂ} {δ : ℝ}
    (h : ∀ t ∈ Icc (0 : ι → ℝ) 1, ‖f t - c‖ ≤ δ) (hv : ∫ t in Icc (0 : ι → ℝ) 1, f t = v) : ‖v - c‖ ≤ δ := by
  have hvol : (volume : Measure (ι → ℝ)).real (Icc 0 1) = 1 := by
    rw [measureReal_def, Real.volume_Icc_pi_toReal (by intro i; simp)]
    simp
  have hfin : (volume : Measure (ι → ℝ)) (Icc 0 1) < ⊤ := isCompact_Icc.measure_lt_top
  have h1 : IntegrableOn f (Icc (0 : ι → ℝ) 1) := hf.continuousOn.integrableOn_compact isCompact_Icc
  have h2 : IntegrableOn (fun _ => c) (Icc (0 : ι → ℝ) 1) := integrableOn_const hfin.ne
  have h3 : ∫ t in Icc (0 : ι → ℝ) 1, (f t - c) = v - c := by
    rw [integral_sub h1 h2, hv, setIntegral_const, hvol, one_smul]
  have h4 := norm_setIntegral_le_of_norm_le_const hfin h
  rwa [h3, hvol, mul_one] at h4

/-! ### The Chern character of degree one -/

theorem perm_one : (Finset.univ : Finset (Equiv.Perm (Fin 1 × Fin 2))) = {1, Equiv.swap (0, 0) (0, 1)} := by
  decide

theorem chernChar_one {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (G : Submodule ℂ F) [G.HasOrthogonalProjection] {f : Fin 1 × Fin 2 → Fin 1 × Fin 2 → F →L[ℂ] F}
    (h : f (0, 1) (0, 0) = -f (0, 0) (0, 1)) : chernChar G 1 f = trOn G (f (0, 0) (0, 1)) := by
  have h0 : trOn G (-f (0, 0) (0, 1)) = -trOn G (f (0, 0) (0, 1)) := by
    have := trOn_smul G (-1) (f (0, 0) (0, 1))
    rwa [neg_one_smul, neg_one_mul] at this
  rw [chernChar, perm_one, Finset.sum_pair (by decide)]
  simp [h, h0]
  ring

theorem expForm_one {Θ : Fin 1 × Fin 2 → Fin 1 × Fin 2 → ℝ} (h : Θ (0, 1) (0, 0) = -Θ (0, 0) (0, 1)) :
    expForm 1 Θ = Θ (0, 0) (0, 1) := by
  rw [expForm, perm_one, Finset.sum_pair (by decide)]
  simp [h]
  ring

/-! ### Period coordinates -/

section Period

variable (R : RefSurface)

theorem symp_single (l l' : Fin R.g ⊕ Fin R.g) :
    symp (Pi.single l 1) (Pi.single l' 1) = pairing R.h R.area (R.basis.e l) (R.basis.e l') := by
  rcases l with i | i <;> rcases l' with j | j
  · rw [R.basis.aa]
    simp [symp, Pi.single_apply]
  · rw [R.basis.ab]
    simp [symp, Pi.single_apply, eq_comm]
  · rw [pairing_swap, R.basis.ab]
    simp [symp, Pi.single_apply, eq_comm]
  · rw [R.basis.bb]
    simp [symp, Pi.single_apply]

theorem sum_single (l : Fin R.g ⊕ Fin R.g) :
    ∑ l', (Pi.single l 1 : Fin R.g ⊕ Fin R.g → ℝ) l' • R.basis.e l' = R.basis.e l := by
  rw [Finset.sum_eq_single l]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

variable {J : Type} [Fintype J] (I' : J → Fin R.g ⊕ Fin R.g) (t : J → ℝ)

theorem sum_coord : ∑ l, (∑ r, t r • (Pi.single (I' r) 1 : Fin R.g ⊕ Fin R.g → ℝ)) l • R.basis.e l =
    ∑ q, t q • R.basis.e (I' q) := by
  have h1 : ∀ l, (∑ r, t r • (Pi.single (I' r) 1 : Fin R.g ⊕ Fin R.g → ℝ)) l • R.basis.e l =
      ∑ r, t r • ((Pi.single (I' r) 1 : Fin R.g ⊕ Fin R.g → ℝ) l • R.basis.e l) := fun l => by
    rw [Finset.sum_apply, Finset.sum_smul]
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.smul_sum, sum_single]

theorem coord_le (hI : Function.Injective I') (ht : t ∈ Icc (0 : J → ℝ) 1) (l : Fin R.g ⊕ Fin R.g) :
    |(∑ r, t r • (Pi.single (I' r) 1 : Fin R.g ⊕ Fin R.g → ℝ)) l| ≤ 1 := by
  classical
  rw [Finset.sum_apply]
  by_cases h : ∃ r, I' r = l
  · obtain ⟨r, rfl⟩ := h
    rw [Finset.sum_eq_single r]
    · have h1 := ht.1 r
      have h2 := ht.2 r
      simp only [Pi.zero_apply, Pi.one_apply] at h1 h2
      simp [abs_of_nonneg h1, h2]
    · intro r' _ hr'
      have : I' r ≠ I' r' := fun h => hr' (hI h).symm
      simp [this]
    · simp
  · push Not at h
    rw [Finset.sum_eq_zero]
    · simp
    · intro r _
      have := (h r).symm
      simp [this]

/-- The curvature of the plot in period coordinates. -/
theorem chern_plot {A : ℝ} {M : MagLine R A} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (W : FockRep M.Space F) (N : ℕ) (a : closedForms R.X) (D : R.X →₀ ℕ)
    (h : ContDiff ℝ ∞ (fun c : Fin R.g ⊕ Fin R.g → ℝ => M.P W (a + ∑ l, c l • R.basis.e l) D N))
    (l l' : Fin R.g ⊕ Fin R.g) :
    chern (fun c : Fin R.g ⊕ Fin R.g → ℝ => M.P W (a + ∑ l, c l • R.basis.e l) D N)
      (∑ r, t r • Pi.single (I' r) 1) (Pi.single l 1) (Pi.single l' 1) =
    M.chernAt W N (a + ∑ q, t q • R.basis.e (I' q)) D (R.basis.e l) (R.basis.e l') := by
  have h1 := chernAt_family W N a D R.basis.e (∑ r, t r • Pi.single (I' r) 1) (Pi.single l 1) (Pi.single l' 1)
    (h.differentiable (by simp) _)
  rw [sum_coord, sum_single, sum_single] at h1
  exact h1.symm

end Period

/-! ### The trace of the curvature for two forms of the basis -/

theorem mean_trace (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (k : ℕ)
    {l l' : Fin R.g ⊕ Fin R.g} (hne : l ≠ l') (m : ℕ) : ∃ C : ℝ, Eventually R A k fun M N F _ _ _ W a D =>
      ‖M.tr W a D N (M.chernAt W N a D (R.basis.e l) (R.basis.e l')) +
        3 ^ R.g * ((1 / 3 * pairing R.h R.area (R.basis.e l) (R.basis.e l') : ℝ) : ℂ)‖ ≤ C / M.L ^ m := by
  have hr := rankStatement KZ R A k
  obtain ⟨C, hC⟩ := trace_const F2 R A k hr (R.basis.e l) (R.basis.e l') (R.basis.e l) (R.basis.e l') m
  have hr' : Eventually R A k fun M N F _ _ _ W a D => Module.finrank ℂ (M.ground W a D N) = 3 ^ R.g := hr
  refine ⟨C, ev_mono (ev_and hC hr') (k + 9 * R.g + 9) ?_⟩
  intro M N F _ _ _ W a D hL _ hN hD H
  let I' : Fin 1 × Fin 2 → Fin R.g ⊕ Fin R.g := fun q => if q.2 = 0 then l else l'
  have hI : Function.Injective I' := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    have hi : i = i' := Subsingleton.elim _ _
    subst hi
    fin_cases j <;> fin_cases j' <;> simp_all [I']
  obtain ⟨hsm, hint⟩ := ground_chern KZ R A M N k (large_N M hN hL) hN W a D hD
  have h1 := hint 1 I' hI
  have e1 : ∀ t : Fin 1 × Fin 2 → ℝ,
      chernChar (M.ground W (a + ∑ q, t q • R.basis.e (I' q)) D N).topologicalClosure 1 (fun q q' =>
        chern (fun c : Fin R.g ⊕ Fin R.g → ℝ => M.P W (a + ∑ l, c l • R.basis.e l) D N)
          (∑ r, t r • Pi.single (I' r) 1) (Pi.single (I' q) 1) (Pi.single (I' q') 1)) =
      M.tr W (a + ∑ q, t q • R.basis.e (I' q)) D N
        (M.chernAt W N (a + ∑ q, t q • R.basis.e (I' q)) D (R.basis.e l) (R.basis.e l')) := by
    intro t
    refine (chernChar_one _ ?_).trans ?_
    · exact chern_swap _ _ _ _
    · exact congrArg _ (chern_plot R I' t W N a D hsm l l')
  simp only [e1] at h1
  have e2 : expForm 1 (fun q q' : Fin 1 × Fin 2 => -(1 / 3) * symp (Pi.single (I' q) 1) (Pi.single (I' q') 1)) =
      -(1 / 3 * pairing R.h R.area (R.basis.e l) (R.basis.e l')) := by
    rw [expForm_one]
    · rw [symp_single]
      change -(1 / 3) * pairing R.h R.area (R.basis.e l) (R.basis.e l') = _
      ring
    · rw [symp_single, symp_single, pairing_swap]
      ring
  rw [e2] at h1
  have hcont : Continuous fun t : Fin 1 × Fin 2 → ℝ => M.tr W (a + ∑ q, t q • R.basis.e (I' q)) D N
      (M.chernAt W N (a + ∑ q, t q • R.basis.e (I' q)) D (R.basis.e l) (R.basis.e l')) := by
    refine tr_continuous W N D (pow_pos three_pos R.g) (fun t => (H _).2) ?_ fun t => P_chernAt W N _ D _ _
    simp only [← fun t => chern_plot R I' t W N a D hsm l l']
    exact (continuous_chern hsm _ _).comp (by fun_prop)
  have h2 := mean_close hcont (c := M.tr W a D N (M.chernAt W N a D (R.basis.e l) (R.basis.e l')))
    (δ := C / M.L ^ m) (fun t ht => ?_) h1
  · rw [← norm_neg]
    convert h2 using 2
    push_cast
    ring
  · have h3 := ((H a).1 _ (coord_le R I' t hI ht)).1
    rwa [sum_coord] at h3

/-! ### Genus zero -/

theorem starProj_eq_sum {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (G : Submodule ℂ F) [G.HasOrthogonalProjection] {ι : Type} [Fintype ι]
    (b : OrthonormalBasis ι ℂ G) (x : F) : G.starProjection x = ∑ i, ⟪(b i : F), x⟫_ℂ • (b i : F) := by
  have h6 := congrArg Subtype.val (b.sum_repr (G.orthogonalProjectionOnto x))
  change _ = G.starProjection x at h6
  rw [← h6, AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Submodule.coe_smul, b.repr_apply_apply]
  congr 1
  exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (b i) x

/-- The multiplication by a measurable phase is a unitary. -/
theorem exists_mul {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]
    (M : LineData X) {f : X → ℝ} (hf : Measurable f) : ∃ V : M.Space ≃ₗᵢ[ℂ] M.Space,
      M.IsMul (fun x => exp (2 * Real.pi * I * f x)) V := by
  have hm : ∀ s : ℝ, Measurable fun x => exp (2 * Real.pi * I * (s * f x : ℝ)) := fun s => by fun_prop
  have hn : ∀ (s : ℝ) x, ‖exp (2 * Real.pi * I * (s * f x : ℝ))‖ = 1 := fun s x => by
    have : 2 * Real.pi * I * (s * f x : ℝ) = ((2 * Real.pi * (s * f x) : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [this, norm_exp_ofReal_mul_I]
  choose T hT using fun s : ℝ => exists_isMult (ν := M.ν) (hm s) (B := 1) fun x => (hn s x).le
  have hinv : ∀ s, T s ∘L T (-s) = ContinuousLinearMap.id ℂ _ := fun s => by
    refine ContinuousLinearMap.ext fun g => Lp.ext ?_
    filter_upwards [hT s (T (-s) g), hT (-s) g] with x h1 h2
    rw [ContinuousLinearMap.comp_apply, h1, h2, ← mul_assoc, ← Complex.exp_add]
    have : 2 * Real.pi * I * (s * f x : ℝ) + 2 * Real.pi * I * (-s * f x : ℝ) = 0 := by
      push_cast; ring
    rw [this, Complex.exp_zero, one_mul]
    rfl
  have hinv' : T (-1) ∘L T 1 = ContinuousLinearMap.id ℂ _ := by
    have := hinv (-1)
    rwa [neg_neg] at this
  refine ⟨⟨LinearEquiv.ofLinearMap (T 1 : M.Space →ₗ[ℂ] M.Space) (T (-1) : M.Space →ₗ[ℂ] M.Space)
    (LinearMap.ext fun g => congrArg (fun S : M.Space →L[ℂ] M.Space => S g) (hinv 1))
    (LinearMap.ext fun g => congrArg (fun S : M.Space →L[ℂ] M.Space => S g) hinv'), fun g => ?_⟩,
    fun g => ?_⟩
  · change ‖T 1 g‖ = ‖g‖
    rw [Lp.norm_def, Lp.norm_def]
    refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
      (Lp.aestronglyMeasurable _) ?_)
    filter_upwards [hT 1 g] with x hx
    rw [hx, norm_mul, hn, one_mul]
  · change T 1 g =ᵐ[M.ν] _
    filter_upwards [hT 1 g] with x hx
    rw [hx]
    simp

/-- In genus zero the ground spaces are lines and all closed forms are exact, and the trace of the curvature
vanishes. -/
theorem trace_zero (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (k : ℕ)
    (hg : R.g = 0) {b b' : closedForms R.X} {f f' : R.X → ℝ} (hf : IsDiff b f) (hf' : IsDiff b' f') :
    Eventually R A k fun M N F _ _ _ W a D => M.tr W a D N (M.chernAt W N a D b b') = 0 := by
  have hr : Eventually R A k fun M N F _ _ _ W a D => Module.finrank ℂ (M.ground W a D N) = 3 ^ R.g :=
    rankStatement KZ R A k
  refine ev_mono (ev_and hr (ev_and (smooth_family F2 R A k ![b, b']) (gauge_family F2 R A k))) 0 ?_
  intro M N F _ _ _ W a D _ _ _ _ H
  let Φ : ℝ × ℝ → F →L[ℂ] F := fun t => M.P W (a + t.1 • b + t.2 • b') D N
  have hΦ : ContDiff ℝ ∞ Φ := by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (![q.1, q.2] : Fin 2 → ℝ) := by
      refine contDiff_pi.2 fun i => ?_
      fin_cases i
      · exact contDiff_fst
      · exact contDiff_snd
    have h2 := (H a).2.1.comp h1
    have h3 : Φ = (fun t : Fin 2 → ℝ => M.P W (a + ∑ i, t i • (![b, b'] : Fin 2 → closedForms R.X) i) D N) ∘
        fun q : ℝ × ℝ => (![q.1, q.2] : Fin 2 → ℝ) := by
      funext q
      simp [Φ, Fin.sum_univ_two, add_assoc]
    rw [h3]
    exact h2
  -- the gauge transformations
  have hms : ∀ {u : R.X → ℝ}, SmoothFun u → ∀ s : ℝ, Measurable fun x => s * u x := fun hu s =>
    (continuous_const.mul hu.continuous).measurable
  choose V hV using fun s => exists_mul M.toLineData (hms hf.1 s)
  choose V' hV' using fun s => exists_mul M.toLineData (hms hf'.1 s)
  choose Γ hΓ using fun s => W.exists_lift (V s)
  choose Γ' hΓ' using fun s => W.exists_lift (V' s)
  have hc : ∀ s t v, Γ s (Γ' t v) = Γ' t (Γ s v) := by
    intro s t v
    have h1 : (V' t).trans (V s) = (V s).trans (V' t) := by
      refine LinearIsometryEquiv.ext fun g => Lp.ext ?_
      filter_upwards [hV s (V' t g), hV' t g, hV' t (V s g), hV s g] with x x1 x2 x3 x4
      rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, x1, x2, x3, x4]
      ring
    have h2 := FockRep.IsLift.trans W (hΓ' t) (hΓ s)
    rw [h1] at h2
    have h3 := FockRep.IsLift.unique W h2 (FockRep.IsLift.trans W (hΓ s) (hΓ' t))
    exact congrArg (fun U : F ≃ₗᵢ[ℂ] F => U v) h3
  have hid : ∀ {V₀ : M.Space ≃ₗᵢ[ℂ] M.Space} {Γ₀ : F ≃ₗᵢ[ℂ] F} {u : R.X → ℝ},
      M.IsMul (fun x => exp (2 * Real.pi * I * ((0 * u x : ℝ) : ℂ))) V₀ → W.IsLift V₀ Γ₀ → ∀ v, Γ₀ v = v := by
    intro V₀ Γ₀ u hV₀ hΓ₀ v
    have h1 : V₀ = LinearIsometryEquiv.refl ℂ _ := by
      refine LinearIsometryEquiv.ext fun g => Lp.ext ?_
      filter_upwards [hV₀ g] with x hx
      rw [hx]
      simp
    have h2 : W.IsLift V₀ (LinearIsometryEquiv.refl ℂ F) := by
      rw [h1]
      exact ⟨rfl, fun _ _ => rfl⟩
    rw [FockRep.IsLift.unique W hΓ₀ h2]
    rfl
  -- a unit vector in the line
  have hG : Module.finrank ℂ (M.ground W a D N) = 1 := by rw [(H a).1, hg, pow_zero]
  have hfin : FiniteDimensional ℂ (M.ground W a D N) := Module.finite_of_finrank_pos (by omega)
  have hcl : (M.ground W a D N).topologicalClosure = M.ground W a D N :=
    (Submodule.closed_of_finiteDimensional _).submodule_topologicalClosure_eq
  have hfin' : FiniteDimensional ℂ (M.ground W a D N).topologicalClosure := by rw [hcl]; exact hfin
  have hG' : Module.finrank ℂ (M.ground W a D N).topologicalClosure = 1 := by rw [hcl]; exact hG
  let e := (stdOrthonormalBasis ℂ (M.ground W a D N).topologicalClosure).reindex (finCongr hG')
  set ψ : F := (e 0 : F) with hψ
  have hψ1 : ⟪ψ, ψ⟫_ℂ = 1 := by
    have h1 : ‖ψ‖ = 1 := e.orthonormal.1 0
    rw [inner_self_eq_norm_sq_to_K, h1]
    simp
  have hΦ0 : Φ 0 = M.P W a D N := by simp [Φ]
  have h0 : ∀ v, Φ 0 v = ⟪ψ, v⟫_ℂ • ψ := fun v => by
    rw [hΦ0]
    have h1 := starProj_eq_sum (M.ground W a D N).topologicalClosure e v
    rw [Fin.sum_univ_one] at h1
    exact h1
  have htr : M.tr W a D N (M.chernAt W N a D b b') = ⟪ψ, M.chernAt W N a D b b' ψ⟫_ℂ := by
    have h1 := trOn_eq_sum (M.ground W a D N).topologicalClosure e (M.chernAt W N a D b b')
    rw [Fin.sum_univ_one] at h1
    exact h1
  rw [htr]
  refine rank_one_flat hΦ (fun q => P_proj W N _ D) hc h0 hψ1 (hid (hV 0) (hΓ 0)) (hid (hV' 0) (hΓ' 0)) ?_
  intro s t v
  have h1 : a + s • b + t • b' = (a + t • b') + s • b := by abel
  change M.P W (a + s • b + t • b') D N (Γ s (Γ' t v)) = _
  rw [h1, (H (a + t • b')).2.2 (s • b) _ (V s) (Γ s) (isDiff_smul hf s) (hV s) (hΓ s),
    (H a).2.2 (t • b') _ (V' t) (Γ' t) (isDiff_smul hf' t) (hV' t) (hΓ' t), hΦ0]

/-! ### The trace of the curvature for any two closed forms -/

/-- The trace of the curvature for `b`, `b'` has the expected value, up to rapidly small errors. -/
def Val (R : RefSurface) (A : ℝ) (k : ℕ) (b b' : closedForms R.X) : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, Eventually R A k fun M N F _ _ _ W a D =>
    ‖M.tr W a D N (M.chernAt W N a D b b') + 3 ^ R.g * ((1 / 3 * pairing R.h R.area b b' : ℝ) : ℂ)‖ ≤
      C / M.L ^ m

section Value

variable {R : RefSurface} {A : ℝ} {k : ℕ} {b b₁ b₂ b' : closedForms R.X}

theorem val_add (F2 : DbarL2Estimate) (h₁ : Val R A k b₁ b') (h₂ : Val R A k b₂ b') :
    Val R A k (b₁ + b₂) b' := by
  intro m
  obtain ⟨C₁, H₁⟩ := h₁ m
  obtain ⟨C₂, H₂⟩ := h₂ m
  refine ⟨C₁ + C₂, ev_mono (ev_and (ev_and H₁ H₂) (chernAt_linear F2 R A k b₁ b₂ b' 0)) 0 ?_⟩
  intro M N F _ _ _ W a D _ _ _ _ H
  obtain ⟨⟨h1, h2⟩, h3, -, -⟩ := H a
  rw [h3, LineData.tr, trOn_add, pairing_add_left, add_div]
  refine le_trans (le_of_eq_of_le ?_ (norm_add_le _ _)) (add_le_add h1 h2)
  congr 1
  simp only [LineData.tr]
  push_cast
  ring

theorem val_smul (F2 : DbarL2Estimate) (r : ℝ) (h : Val R A k b b') : Val R A k (r • b) b' := by
  intro m
  obtain ⟨C, H⟩ := h m
  refine ⟨|r| * C, ev_mono (ev_and H (chernAt_linear F2 R A k b b b' r)) 0 ?_⟩
  intro M N F _ _ _ W a D _ _ _ _ H
  obtain ⟨h1, -, h3, -⟩ := H a
  rw [h3, LineData.tr, trOn_smul, pairing_smul_left, mul_div_assoc]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 (abs_nonneg r))
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul]
  congr 1
  simp only [LineData.tr]
  push_cast
  ring

theorem val_swap (F2 : DbarL2Estimate) (h : Val R A k b b') : Val R A k b' b := by
  intro m
  obtain ⟨C, H⟩ := h m
  refine ⟨C, ev_mono (ev_and H (chernAt_linear F2 R A k b b b' 0)) 0 ?_⟩
  intro M N F _ _ _ W a D _ _ _ _ H
  obtain ⟨h1, -, -, h3⟩ := H a
  have h4 : M.tr W a D N (-M.chernAt W N a D b b') = -M.tr W a D N (M.chernAt W N a D b b') := by
    have := trOn_smul (M.ground W a D N).topologicalClosure (-1) (M.chernAt W N a D b b')
    rwa [neg_one_smul, neg_one_mul] at this
  rw [h3, h4, pairing_swap]
  refine le_trans (le_of_eq ?_) h1
  rw [← norm_neg]
  congr 1
  push_cast
  ring

theorem val_self : Val R A k b b := by
  intro m
  refine ⟨0, ev_mono ev_true 0 ?_⟩
  intro M N F _ _ _ W a D _ _ _ _ _
  have h1 : M.chernAt W N a D b b = 0 := by
    have h2 := chern_self (fun t : ℝ × ℝ => M.P W (a + t.1 • b + t.2 • b) D N) 0 (1, 0)
    -- the two coordinate directions give the same derivative
    have h3 : fderiv ℝ (fun t : ℝ × ℝ => M.P W (a + t.1 • b + t.2 • b) D N) 0 (0, 1) =
        fderiv ℝ (fun t : ℝ × ℝ => M.P W (a + t.1 • b + t.2 • b) D N) 0 (1, 0) := by
      have h4 : (fun t : ℝ × ℝ => M.P W (a + t.1 • b + t.2 • b) D N) =
          (fun t : ℝ × ℝ => M.P W (a + t.1 • b + t.2 • b) D N) ∘ ContinuousLinearEquiv.prodComm ℝ ℝ ℝ := by
        funext t
        simp only [Function.comp_apply, ContinuousLinearEquiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
        congr 1
        abel
      have h5 := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).comp_right_fderiv
        (f := fun t : ℝ × ℝ => M.P W (a + t.1 • b + t.2 • b) D N) (x := 0)
      rw [← h4, map_zero] at h5
      have h6 := congrArg (fun T : ℝ × ℝ →L[ℝ] F →L[ℂ] F => T (0, 1)) h5
      simpa using h6
    rw [LineData.chernAt, chern, curvature, h3]
    simp
  have h2 : M.tr W a D N 0 = 0 := by simp [LineData.tr, trOn]
  rw [h1, h2, pairing_self]
  simp

theorem val_cancel (F2 : DbarL2Estimate) (h : Val R A k (b₁ + b₂) b') (h₁ : Val R A k b₁ b') :
    Val R A k b₂ b' := by
  have h2 := val_add F2 h (val_smul F2 (-1) h₁)
  have h3 : b₁ + b₂ + (-1 : ℝ) • b₁ = b₂ := by module
  rwa [h3] at h2

theorem val_sum (F2 : DbarL2Estimate) {ι : Type} (s : Finset ι) {c : ι → closedForms R.X}
    (h : ∀ i ∈ s, Val R A k (c i) b') : Val R A k (∑ i ∈ s, c i) b' := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using val_smul F2 0 (val_self (R := R) (A := A) (k := k) (b := b'))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact val_add F2 (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Two forms of the basis, changed by exact forms. -/
theorem val_shift (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) {l l' : Fin R.g ⊕ Fin R.g} (hne : l ≠ l')
    {c c' : closedForms R.X} {f f' : R.X → ℝ} (hc : IsDiff c f) (hc' : IsDiff c' f') :
    Val R A k (R.basis.e l + c) (R.basis.e l' + c') := by
  classical
  let d : Fin R.g ⊕ Fin R.g → closedForms R.X := fun j => if j = l then c else c'
  let u : Fin R.g ⊕ Fin R.g → R.X → ℝ := fun j => if j = l then f else f'
  have hd : ∀ j, IsDiff (d j) (u j) := fun j => by
    by_cases h : j = l
    · simpa [d, u, h] using hc
    · simpa [d, u, h] using hc'
  intro m
  obtain ⟨C, L₀, H⟩ := mean_trace F2 KZ (rebase R hd) A k (l := l) (l' := l') hne m
  refine ⟨C, L₀, fun M hM N hN F _ _ _ W a D hD => ?_⟩
  have h1 := H (rebaseLine R hd M) hM N hN F W a D hD
  have e1 : (rebase R hd).basis.e l = R.basis.e l + c := by
    change R.basis.e l + d l = _
    simp [d]
  have e2 : (rebase R hd).basis.e l' = R.basis.e l' + c' := by
    change R.basis.e l' + d l' = _
    simp [d, hne.symm]
  rw [e1, e2] at h1
  exact h1

/-- In genus zero all closed forms are exact. -/
theorem exact_of_zero (hg : R.g = 0) (b : closedForms R.X) : ∃ f, IsDiff b f := by
  obtain ⟨t, f, h⟩ := R.basis.span b
  have : IsEmpty (Fin R.g ⊕ Fin R.g) := by
    rw [hg]
    infer_instance
  rw [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at h
  exact ⟨f, h⟩

theorem value (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (b b' : closedForms R.X) : Val R A k b b' := by
  by_cases hg : R.g = 0
  · obtain ⟨f, hf⟩ := exact_of_zero hg b
    obtain ⟨f', hf'⟩ := exact_of_zero hg b'
    refine fun m => ⟨0, ev_mono (trace_zero F2 KZ R A k hg hf hf') 0 ?_⟩
    intro M N F _ _ _ W a D _ _ _ _ H
    rw [H a, pairing_exact R hf]
    simp
  have hsw : ∀ l : Fin R.g ⊕ Fin R.g, l.swap ≠ l := by rintro (i | i) <;> simp
  have h0 : IsDiff (0 : closedForms R.X) fun _ => 0 := isDiff_zero
  -- two forms of the basis
  have hee : ∀ l l', Val R A k (R.basis.e l) (R.basis.e l') := fun l l' => by
    by_cases h : l = l'
    · subst h
      exact val_self
    · simpa using val_shift F2 KZ (A := A) (k := k) h h0 h0
  -- an exact form and a form of the basis
  have hce : ∀ {c : closedForms R.X} {f : R.X → ℝ}, IsDiff c f → ∀ l', Val R A k c (R.basis.e l') := by
    intro c f hc l'
    have h1 := val_shift F2 KZ (A := A) (k := k) (hsw l') hc h0
    rw [add_zero] at h1
    exact val_cancel F2 h1 (hee _ _)
  -- two exact forms
  have hcc : ∀ {c c' : closedForms R.X} {f f' : R.X → ℝ}, IsDiff c f → IsDiff c' f' → Val R A k c c' := by
    intro c c' f f' hc hc'
    let l' : Fin R.g ⊕ Fin R.g := .inl ⟨0, by omega⟩
    have h1 := val_shift F2 KZ (A := A) (k := k) (hsw l') hc hc'
    have h2 := val_shift F2 KZ (A := A) (k := k) (hsw l') h0 hc'
    rw [add_zero] at h2
    have h3 := val_cancel F2 h1 h2
    exact val_swap F2 (val_cancel F2 (val_swap F2 h3) (val_swap F2 (hce hc l')))
  -- the general case
  have hsplit : ∀ d : closedForms R.X, (∀ l, Val R A k (R.basis.e l) d) →
      (∀ {c : closedForms R.X} {f : R.X → ℝ}, IsDiff c f → Val R A k c d) → ∀ b, Val R A k b d := by
    intro d h1 h2 b
    obtain ⟨t, f, hf⟩ := R.basis.span b
    have h3 : b = ∑ l, t l • R.basis.e l + (b - ∑ l, t l • R.basis.e l) := by abel
    rw [h3]
    exact val_add F2 (val_sum F2 _ fun l _ => val_smul F2 _ (h1 l)) (h2 hf)
  refine val_swap F2 (hsplit b (fun l => ?_) (fun hc => ?_) b')
  · exact val_swap F2 (hsplit _ (fun l' => hee l' l) (fun hc => hce hc l) b)
  · exact val_swap F2 (hsplit _ (fun l' => val_swap F2 (hce hc l')) (fun hc' => hcc hc' hc) b)

end Value

/-! ### One matrix -/

theorem one_matrix (F2 : DbarL2Estimate) (R : RefSurface) (A : ℝ) (k : ℕ)
    (hr : RankStatement R A k) (i : Fin R.g) (b b' : closedForms R.X) {ε : ℝ} (hε : 0 < ε) :
    Eventually R A k fun M N F _ _ _ W a D => ‖M.chernAt W N a D b b' -
      ((pairing R.h R.area b b' : ℝ) : ℂ) •
        M.chernAt W N a D (R.basis.e (.inl i)) (R.basis.e (.inr i))‖ ≤ ε := by
  set κ := pairing R.h R.area b b' with hκ
  set e := R.basis.e (.inl i) with he
  set e' := R.basis.e (.inr i) with he'
  have hee : pairing R.h R.area e e' = 1 := by rw [he, he', R.basis.ab, ite_eq_left rfl]
  obtain ⟨p, c, c', f, f', hc, hc', hw⟩ := exists_exact_sum R ![b, (-κ) • e] ![b', e'] (by
    simp [Fin.sum_univ_two, pairing_smul_left, hee, ← hκ])
  obtain ⟨C, hC⟩ := wedge_small F2 R A k (2 + p) (Fin.append ![b, (-κ) • e] fun j => (-1 : ℝ) • c j)
    (Fin.append ![b', e'] c') (fun x => by
      simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, wedge_smul_left]
      rw [hw x, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j _ => by ring)
  have hp : 0 < ε / (2 * (p + 1)) := by positivity
  have h1 := ev_all fun j => exact_small F2 R A k hr (c j) (c' j) (f j) (f' j) (hc j) (hc' j) hp
  have h2 := ev_all fun j => chernAt_linear F2 R A k (c j) (c j) (c' j) (-1)
  have h3 := chernAt_linear F2 R A k e e e' (-κ)
  refine ev_mono (ev_and hC (ev_and h1 (ev_and h2 h3))) (2 * |C| / ε) ?_
  intro M N F _ _ _ W a D hL hL1 _ _ H
  obtain ⟨g1, g2, g3, g4⟩ := H a
  have e1 : ∑ j, M.chernAt W N a D ((Fin.append ![b, (-κ) • e] fun j => (-1 : ℝ) • c j) j)
      ((Fin.append ![b', e'] c') j) =
      M.chernAt W N a D b b' - (κ : ℂ) • M.chernAt W N a D e e' - ∑ j, M.chernAt W N a D (c j) (c' j) := by
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, fun j => (g3 j).2.1, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, g4.2.1]
    push_cast
    simp only [neg_smul, one_smul, Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [e1] at g1
  have hL0 : 0 < M.L := M.L_pos
  have g5 : C / M.L ≤ ε / 2 := by
    rw [div_le_iff₀ hL0]
    rw [div_le_iff₀ hε] at hL
    have := le_abs_self C
    nlinarith
  have g6 : ‖∑ j, M.chernAt W N a D (c j) (c' j)‖ ≤ ε / 2 := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => g2 j).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hp0 : (0 : ℝ) ≤ p := p.cast_nonneg
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  calc _ = ‖(M.chernAt W N a D b b' - (κ : ℂ) • M.chernAt W N a D e e' -
        ∑ j, M.chernAt W N a D (c j) (c' j)) + ∑ j, M.chernAt W N a D (c j) (c' j)‖ := by
        rw [sub_add_cancel]
    _ ≤ C / M.L + ε / 2 := (norm_add_le _ _).trans (add_le_add g1 g6)
    _ ≤ ε := by linarith

/-- On the sphere the curvature tends to zero. -/
theorem scalar_zero (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (k : ℕ)
    (hg : R.g = 0) (b b' : closedForms R.X) {ε : ℝ} (hε : 0 < ε) :
    Eventually R A k fun M N F _ _ _ W a D =>
      ‖M.chernAt W N a D b b' + ((1 / 3 * pairing R.h R.area b b' : ℝ) : ℂ) • M.P W a D N‖ ≤ ε := by
  obtain ⟨f, hf⟩ := exact_of_zero hg b
  obtain ⟨f', hf'⟩ := exact_of_zero hg b'
  refine ev_mono (exact_small F2 R A k (rankStatement KZ R A k) b b' f f' hf hf' hε) 0 ?_
  intro M N F _ _ _ W a D _ _ _ _ H
  rw [pairing_exact R hf]
  simpa using H a

/-! ### The Chern character of degree two -/

theorem chernChar_two {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (G : Submodule ℂ F) [G.HasOrthogonalProjection] (f : Fin 2 × Fin 2 → Fin 2 × Fin 2 → F →L[ℂ] F) :
    chernChar G 2 f = (1 / 8 : ℂ) * ∑ σ : Equiv.Perm (Fin 2 × Fin 2), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      trOn G (f (σ (0, 0)) (σ (0, 1)) * f (σ (1, 0)) (σ (1, 1))) := by
  rw [chernChar]
  have h1 : (1 / (2 ^ 2 * (Nat.factorial 2 : ℕ)) : ℂ) = 1 / 8 := by norm_num [Nat.factorial]
  rw [h1]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => ?_)
  simp [List.ofFn_succ]

/-- The symplectic form on the four vectors `a₁, b₁, a₂, b₂`. -/
def tab (q q' : Fin 2 × Fin 2) : ℤ :=
  if q.1 = q'.1 then (if q.2 = 0 ∧ q'.2 = 1 then 1 else if q.2 = 1 ∧ q'.2 = 0 then -1 else 0) else 0

theorem tab_sum : ∑ σ : Equiv.Perm (Fin 2 × Fin 2), (Equiv.Perm.sign σ : ℤ) *
    (tab (σ (0, 0)) (σ (0, 1)) * tab (σ (1, 0)) (σ (1, 1))) = 8 := by
  decide +kernel

theorem abs_tab_le (q q' : Fin 2 × Fin 2) : ‖(tab q q' : ℂ)‖ ≤ 1 := by
  unfold tab
  split_ifs <;> simp

theorem expForm_two {Θ : Fin 2 × Fin 2 → Fin 2 × Fin 2 → ℝ} (h : ∀ q q', Θ q q' = -(1 / 3) * (tab q q' : ℝ)) :
    expForm 2 Θ = 1 / 9 := by
  have h1 : (1 / (2 ^ 2 * (Nat.factorial 2 : ℕ)) : ℝ) = 1 / 8 := by norm_num [Nat.factorial]
  have h2 := congrArg (fun z : ℤ => (z : ℝ)) tab_sum
  push_cast at h2
  rw [expForm, h1]
  have h3 : ∀ σ : Equiv.Perm (Fin 2 × Fin 2), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 2, Θ (σ (i, 0)) (σ (i, 1)) =
      1 / 9 * (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((tab (σ (0, 0)) (σ (0, 1)) : ℝ) * (tab (σ (1, 0)) (σ (1, 1)) : ℝ))) := by
    intro σ
    rw [Fin.prod_univ_two, h, h]
    ring
  rw [Finset.sum_congr rfl fun σ _ => h3 σ, ← Finset.mul_sum, h2]
  norm_num

/-- If every value is close to a multiple of one operator `T`, the character is close to the trace of `T²`. -/
theorem chernChar_close {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (G : Submodule ℂ F) [G.HasOrthogonalProjection] {r : ℕ} (hG : FiniteDimensional ℂ G)
    (hr : Module.finrank ℂ G = r) {f : Fin 2 × Fin 2 → Fin 2 × Fin 2 → F →L[ℂ] F} {T : F →L[ℂ] F} {K η : ℝ}
    (hη : 0 ≤ η) (hT : ‖T‖ ≤ K) (hf : ∀ q q', ‖f q q'‖ ≤ K) (h : ∀ q q', ‖f q q' - (tab q q' : ℂ) • T‖ ≤ η) :
    ‖chernChar G 2 f - trOn G (T * T)‖ ≤ 6 * r * K * η := by
  have hK : 0 ≤ K := (norm_nonneg _).trans hT
  have h2 := congrArg (fun z : ℤ => (z : ℂ)) tab_sum
  push_cast at h2
  have h3 : chernChar G 2 f - trOn G (T * T) = (1 / 8 : ℂ) * ∑ σ : Equiv.Perm (Fin 2 × Fin 2),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * trOn G (f (σ (0, 0)) (σ (0, 1)) * f (σ (1, 0)) (σ (1, 1)) -
        ((tab (σ (0, 0)) (σ (0, 1)) : ℂ) * (tab (σ (1, 0)) (σ (1, 1)) : ℂ)) • (T * T)) := by
    simp only [trOn_sub, trOn_smul, mul_sub, Finset.sum_sub_distrib, ← mul_assoc]
    rw [chernChar_two]
    congr 1
    rw [← Finset.sum_mul]
    simp only [← mul_assoc] at h2
    rw [h2]
    ring
  have h4 : ∀ q₁ q₂ q₃ q₄, ‖f q₁ q₂ * f q₃ q₄ - ((tab q₁ q₂ : ℂ) * (tab q₃ q₄ : ℂ)) • (T * T)‖ ≤ 2 * K * η := by
    intro q₁ q₂ q₃ q₄
    have h5 : f q₁ q₂ * f q₃ q₄ - ((tab q₁ q₂ : ℂ) * (tab q₃ q₄ : ℂ)) • (T * T) =
        (f q₁ q₂ - (tab q₁ q₂ : ℂ) • T) * f q₃ q₄ +
          ((tab q₁ q₂ : ℂ) • T) * (f q₃ q₄ - (tab q₃ q₄ : ℂ) • T) := by
      rw [sub_mul, mul_sub, smul_mul_smul_comm]
      abel
    have h6 : ‖(tab q₁ q₂ : ℂ) • T‖ ≤ K := by
      rw [norm_smul]
      calc _ ≤ 1 * K := mul_le_mul (abs_tab_le _ _) hT (norm_nonneg _) zero_le_one
        _ = K := one_mul K
    rw [h5]
    calc _ ≤ η * K + K * η := (norm_add_le _ _).trans (add_le_add
          ((norm_mul_le _ _).trans (mul_le_mul (h _ _) (hf _ _) (norm_nonneg _) hη))
          ((norm_mul_le _ _).trans (mul_le_mul h6 (h _ _) (norm_nonneg _) hK)))
      _ = 2 * K * η := by ring
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin 2 × Fin 2))).card = 24 := by
    rw [Finset.card_univ, Fintype.card_perm]
    rfl
  rw [h3, norm_mul]
  have h5 : ‖∑ σ : Equiv.Perm (Fin 2 × Fin 2),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * trOn G (f (σ (0, 0)) (σ (0, 1)) * f (σ (1, 0)) (σ (1, 1)) -
        ((tab (σ (0, 0)) (σ (0, 1)) : ℂ) * (tab (σ (1, 0)) (σ (1, 1)) : ℂ)) • (T * T))‖ ≤
      24 * (r * (2 * K * η)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => r * (2 * K * η)) fun σ _ => ?_).trans ?_)
    · have h6 : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [norm_mul, h6, one_mul]
      refine (norm_trOn_le _ _).trans ?_
      rw [hr]
      exact mul_le_mul_of_nonneg_left (h4 _ _ _ _) (Nat.cast_nonneg r)
    · rw [Finset.sum_const, hcard, nsmul_eq_mul]
      norm_num
  calc _ ≤ 1 / 8 * (24 * (r * (2 * K * η))) := by
        refine mul_le_mul ?_ h5 (norm_nonneg _) (by norm_num)
        norm_num
    _ = 6 * r * K * η := by ring

/-! ### Genus at least two -/

theorem tr_P {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] {M : LineData X}
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (W : FockRep M.Space F)
    (N : ℕ) (D : X →₀ ℕ) {a : closedForms X} {r : ℕ} (hr : 0 < r)
    (hG : Module.finrank ℂ (M.ground W a D N) = r) : M.tr W a D N (M.P W a D N) = r := by
  obtain ⟨h1, h2⟩ := ground_closure W N D hr hG
  let e := stdOrthonormalBasis ℂ (M.ground W a D N).topologicalClosure
  have h3 := trOn_eq_sum (M.ground W a D N).topologicalClosure e (M.P W a D N)
  have h4 : ∀ i, ⟪(e i : F), M.P W a D N (e i)⟫_ℂ = 1 := fun i => by
    have h5 : M.P W a D N (e i) = e i := Submodule.starProjection_eq_self_iff.2 (e i).2
    have h6 : ‖(e i : F)‖ = 1 := e.orthonormal.1 i
    rw [h5, inner_self_eq_norm_sq_to_K, h6]
    simp
  simp only [h4] at h3
  refine h3.trans ?_
  simp [h2]

theorem scalar_higher (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (k : ℕ)
    (hg : 2 ≤ R.g) (b b' : closedForms R.X) {ε : ℝ} (hε : 0 < ε) :
    Eventually R A k fun M N F _ _ _ W a D =>
      ‖M.chernAt W N a D b b' + ((1 / 3 * pairing R.h R.area b b' : ℝ) : ℂ) • M.P W a D N‖ ≤ ε := by
  have hr := rankStatement KZ R A k
  have hr' : Eventually R A k fun M N F _ _ _ W a D => Module.finrank ℂ (M.ground W a D N) = 3 ^ R.g := hr
  -- the four forms of the basis
  let ii : Fin 2 → Fin R.g := fun j => ⟨j, by omega⟩
  let I' : Fin 2 × Fin 2 → Fin R.g ⊕ Fin R.g := fun q => if q.2 = 0 then .inl (ii q.1) else .inr (ii q.1)
  have hii : Function.Injective ii := fun i j h => Fin.ext (by simpa [ii] using h)
  have hI : Function.Injective I' := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    fin_cases j <;> fin_cases j' <;> simp_all [I', hii.eq_iff]
  have hS : ∀ q q', pairing R.h R.area (R.basis.e (I' q)) (R.basis.e (I' q')) = (tab q q' : ℝ) := by
    rintro ⟨i, j⟩ ⟨i', j'⟩
    fin_cases j <;> fin_cases j' <;>
      simp [I', tab, R.basis.aa, R.basis.bb, R.basis.ab, hii.eq_iff,
        pairing_swap R (R.basis.e (.inl _)) (R.basis.e (.inr _)), eq_comm, apply_ite]
  set e := R.basis.e (.inl (ii 0)) with he
  set e' := R.basis.e (.inr (ii 0)) with he'
  have he0 : R.basis.e (I' (0, 0)) = e := rfl
  have he1 : R.basis.e (I' (0, 1)) = e' := rfl
  have hee : pairing R.h R.area e e' = 1 := by rw [he, he', R.basis.ab, ite_eq_left rfl]
  -- the constants
  choose Cb hCb using fun q : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) =>
    chernAt_bounded F2 R A k (R.basis.e (I' q.1)) (R.basis.e (I' q.2))
  set K : ℝ := 1 + ∑ q, |Cb q| with hK
  have hK1 : 1 ≤ K := by
    have : 0 ≤ ∑ q, |Cb q| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hKb : ∀ q, Cb q ≤ K := fun q => by
    have := Finset.single_le_sum (f := fun q => |Cb q|) (fun q _ => abs_nonneg _) (Finset.mem_univ q)
    have h2 := le_abs_self (Cb q)
    linarith
  set κ := pairing R.h R.area b b' with hκ
  set r : ℕ := 3 ^ R.g with hrdef
  have hr0 : 0 < r := pow_pos three_pos _
  set τ : ℝ := ε / (2 * (|κ| + 1)) with hτ
  have hτ0 : 0 < τ := by positivity
  set η : ℝ := τ ^ 2 / (6 * r * K + 2) with hη
  have hden : 0 < 6 * r * K + 2 := by positivity
  have hη0 : 0 < η := by positivity
  obtain ⟨C₁, hC₁⟩ := trace_const F2 R A k hr e e' e e' 1
  obtain ⟨C₂, hC₂⟩ := value F2 KZ (R := R) (A := A) (k := k) e e' 1
  have hM := ev_all fun q : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) =>
    one_matrix F2 R A k hr (ii 0) (R.basis.e (I' q.1)) (R.basis.e (I' q.2)) hη0
  have hB := one_matrix F2 R A k hr (ii 0) b b' (half_pos hε)
  refine ev_mono (ev_and hr' (ev_and (ev_all hCb) (ev_and hC₁ (ev_and hC₂ (ev_and hM hB)))))
    ((k + 9 * R.g + 9) + (|C₁| + |C₂|) / η) ?_
  intro M N F _ _ _ W a D hL _ hN hD H
  have hLp := M.L_pos
  have hq0 : 0 ≤ (|C₁| + |C₂|) / η := by positivity
  have hs0 : (0 : ℝ) ≤ k + 9 * R.g + 9 := by positivity
  have hLη : ∀ {C : ℝ}, |C| ≤ |C₁| + |C₂| → C / M.L ^ 1 ≤ η := fun {C} hC => by
    rw [pow_one, div_le_iff₀ hLp]
    have h1 : (|C₁| + |C₂|) / η ≤ M.L := by linarith
    rw [div_le_iff₀ hη0] at h1
    linarith [le_abs_self C]
  obtain ⟨hsm, hint⟩ := ground_chern KZ R A M N k (large_N M hN (by linarith)) hN W a D hD
  have h1 := hint 2 I' hI
  have e2 : expForm 2 (fun q q' : Fin 2 × Fin 2 => -(1 / 3) * symp (Pi.single (I' q) 1) (Pi.single (I' q') 1)) =
      1 / 9 := expForm_two fun q q' => by rw [symp_single, hS]
  rw [e2] at h1
  simp only [chern_plot R I' _ W N a D hsm] at h1
  -- the integrand is continuous
  have hcont : Continuous fun t : Fin 2 × Fin 2 → ℝ =>
      chernChar (M.ground W (a + ∑ q, t q • R.basis.e (I' q)) D N).topologicalClosure 2 fun q q' =>
        M.chernAt W N (a + ∑ q, t q • R.basis.e (I' q)) D (R.basis.e (I' q)) (R.basis.e (I' q')) := by
    simp only [chernChar_two]
    refine continuous_const.mul (continuous_finsetSum _ fun σ _ => continuous_const.mul ?_)
    have hX : ∀ q q', Continuous fun t : Fin 2 × Fin 2 → ℝ =>
        M.chernAt W N (a + ∑ q, t q • R.basis.e (I' q)) D (R.basis.e (I' q)) (R.basis.e (I' q')) := by
      intro q q'
      simp only [← fun t => chern_plot R I' t W N a D hsm (I' q) (I' q')]
      exact (continuous_chern hsm _ _).comp (by fun_prop)
    refine tr_continuous W N D hr0 (fun t => (H _).1) ((hX _ _).mul (hX _ _)) fun t => ⟨?_, ?_⟩
    · rw [← mul_assoc, (P_chernAt W N _ D _ _).1]
    · rw [mul_assoc, (P_chernAt W N _ D _ _).2]
  -- the integrand is close to its value for one matrix
  set T := M.chernAt W N a D e e' with hTdef
  have hclose : ∀ t ∈ Icc (0 : Fin 2 × Fin 2 → ℝ) 1,
      ‖chernChar (M.ground W (a + ∑ q, t q • R.basis.e (I' q)) D N).topologicalClosure 2 (fun q q' =>
        M.chernAt W N (a + ∑ q, t q • R.basis.e (I' q)) D (R.basis.e (I' q)) (R.basis.e (I' q'))) -
        M.tr W a D N (T * T)‖ ≤ 6 * r * K * η + η := by
    intro t ht
    set a' := a + ∑ q, t q • R.basis.e (I' q) with ha'
    obtain ⟨g1, g2, -, -, g5, -⟩ := H a'
    obtain ⟨i1, i2⟩ := ground_closure W N D hr0 g1
    have h3 := chernChar_close (M.ground W a' D N).topologicalClosure i1 i2 hη0.le
      (f := fun q q' => M.chernAt W N a' D (R.basis.e (I' q)) (R.basis.e (I' q')))
      (T := M.chernAt W N a' D e e') (K := K) ((g2 ((0, 0), (0, 1))).trans (hKb _))
      (fun q q' => (g2 (q, q')).trans (hKb _)) (fun q q' => by
        have h4 := g5 (q, q')
        simp only [hS] at h4
        exact_mod_cast h4)
    have h5 := ((H a).2.2.1 _ (coord_le R I' t hI ht)).2
    rw [sum_coord] at h5
    have h6 := h5.trans (hLη (by linarith [abs_nonneg C₂]))
    calc _ = ‖(chernChar (M.ground W a' D N).topologicalClosure 2 (fun q q' =>
          M.chernAt W N a' D (R.basis.e (I' q)) (R.basis.e (I' q'))) -
            trOn (M.ground W a' D N).topologicalClosure (M.chernAt W N a' D e e' * M.chernAt W N a' D e e')) +
          (M.tr W a' D N (M.chernAt W N a' D e e' * M.chernAt W N a' D e e') - M.tr W a D N (T * T))‖ := by
          congr 1
          simp only [LineData.tr]
          ring
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add h3 h6)
  have hsq := mean_close hcont hclose h1
  -- the trace
  obtain ⟨g1, -, -, g4, -, g6⟩ := H a
  have hlin := g4.trans (hLη (by linarith [abs_nonneg C₁]))
  rw [hee] at hlin
  obtain ⟨i1, i2⟩ := ground_closure W N D hr0 g1
  set P := M.P W a D N with hP
  have hPT : P * T = T ∧ T * P = T := P_chernAt W N a D e e'
  have hPP : P * P = P := P_mul_P W N a D
  set Y := T + (1 / 3 : ℂ) • P with hY
  have hYs : IsSelfAdjoint Y := by
    refine (chernAt_symm W N a D e e').add ?_
    rw [IsSelfAdjoint, star_smul, (P_symm W N a D).star_eq]
    congr 1
    simp
  have hYP : Y * P = Y := by rw [hY, add_mul, smul_mul_assoc, hPT.2, hPP]
  have hYY : Y * Y = T * T + (2 / 3 : ℂ) • T + (1 / 9 : ℂ) • P := by
    rw [hY, add_mul, mul_add, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
      hPT.1, hPT.2, hPP]
    module
  have htrY : trOn (M.ground W a D N).topologicalClosure (Y * Y) =
      -((r : ℂ) * (1 / 9) - M.tr W a D N (T * T)) + 2 / 3 * (M.tr W a D N T + r * (1 / 3)) := by
    have h7 := tr_P W N D hr0 g1
    rw [← hP] at h7
    rw [hYY, trOn_add, trOn_add, trOn_smul, trOn_smul]
    change M.tr W a D N (T * T) + 2 / 3 * M.tr W a D N T + 1 / 9 * M.tr W a D N P = _
    rw [h7]
    ring
  have hnorm : ‖Y‖ ^ 2 ≤ τ ^ 2 := by
    have h7 := norm_sq_le_trOn (G := (M.ground W a D N).topologicalClosure) hYs hYP
    refine h7.trans ((Complex.re_le_norm _).trans ?_)
    rw [htrY]
    have h8 : ‖(r : ℂ) * (1 / 9) - M.tr W a D N (T * T)‖ ≤ 6 * r * K * η + η := by
      refine le_trans (le_of_eq ?_) hsq
      congr 2
      rw [hrdef]
      push_cast
      ring
    have h9 : ‖M.tr W a D N T + (r : ℂ) * (1 / 3)‖ ≤ η := by
      refine le_trans (le_of_eq ?_) hlin
      congr 2
      rw [hrdef]
      push_cast
      ring
    calc _ ≤ (6 * r * K * η + η) + 2 / 3 * η := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_neg _).trans_le h8) ?_)
          rw [norm_mul]
          refine mul_le_mul (le_of_eq ?_) h9 (norm_nonneg _) (by norm_num)
          norm_num
      _ ≤ (6 * r * K + 2) * η := by nlinarith
      _ = τ ^ 2 := by rw [hη]; field_simp
  have hYτ : ‖Y‖ ≤ τ := le_of_sq_le_sq hnorm hτ0.le
  have hsplit : M.chernAt W N a D b b' + ((1 / 3 * κ : ℝ) : ℂ) • P =
      (M.chernAt W N a D b b' - (κ : ℂ) • T) + (κ : ℂ) • Y := by
    rw [hY, smul_add, smul_smul]
    push_cast
    module
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have h10 : ‖(κ : ℂ) • Y‖ ≤ ε / 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc |κ| * ‖Y‖ ≤ (|κ| + 1) * τ := mul_le_mul (by linarith) hYτ (norm_nonneg _) (by positivity)
      _ = ε / 2 := by rw [hτ]; field_simp
  linarith

end HigherGenus

/-- **The trace of the curvature**: it is constant in the flux up to rapidly small errors, and its mean over
the torus of fluxes is known. -/
theorem trace_value (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (k : ℕ)
    (b b' : closedForms R.X) (m : ℕ) : ∃ C : ℝ, Eventually R A k fun M N F _ _ _ W a D =>
      ‖M.tr W a D N (M.chernAt W N a D b b') + 3 ^ R.g * ((1 / 3 * pairing R.h R.area b b' : ℝ) : ℂ)‖ ≤
        C / M.L ^ m :=
  HigherGenus.value F2 KZ b b' m

/-- **One matrix.** In genus at least one the curvature for `b`, `b'` is `∫ b ∧ b'` times the curvature for
the first pair of the basis, up to a small error. -/
theorem chernAt_one_matrix (F2 : DbarL2Estimate) (R : RefSurface) (A : ℝ) (k : ℕ)
    (hr : RankStatement R A k) (i : Fin R.g) (b b' : closedForms R.X) {ε : ℝ} (hε : 0 < ε) :
    Eventually R A k fun M N F _ _ _ W a D => ‖M.chernAt W N a D b b' -
      ((pairing R.h R.area b b' : ℝ) : ℂ) •
        M.chernAt W N a D (R.basis.e (.inl i)) (R.basis.e (.inr i))‖ ≤ ε :=
  HigherGenus.one_matrix F2 R A k hr i b b' hε

/-- On the sphere all closed forms are exact, and the curvature tends to zero. -/
theorem flux_scalar_zero (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (k : ℕ)
    (hg : R.g = 0) : FluxScalar R A k :=
  fun b b' _ hε => HigherGenus.scalar_zero F2 KZ R A k hg b b' hε

/-- **Genus at least two.** -/
theorem flux_scalar_higher (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (k : ℕ)
    (hg : 2 ≤ R.g) : FluxScalar R A k :=
  fun b b' _ hε => HigherGenus.scalar_higher F2 KZ R A k hg b b' hε

end LaughlinBerry
