-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.TorusScalar
public import LaughlinBerry.BraidTransport
public import LaughlinBerry.Charge

@[expose] public section

/-!
# From protection to the statements on response, braiding and charge

* `chern_comp`: the curvature in other coordinates.
* `flux_smooth`: the ground projection depends smoothly on the flux.
* `occupation_deriv`: the covariant derivative of an occupation far from a moving pin, for ordered pins.
* `twoStrands`: the braid of a closed path around a resting point.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex LaughlinSurface

noncomputable section

namespace LaughlinBerry

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The curvature of a family in other coordinates. -/
theorem curvature_comp {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
    [NormedSpace ℝ V'] {Φ : V → F →L[ℂ] F} {f : V' → V} {f' : V' →L[ℝ] V} {p : V'}
    (hΦ : DifferentiableAt ℝ Φ (f p)) (hf : HasFDerivAt f f' p) (u v : V') :
    curvature (fun q => Φ (f q)) p u v = curvature Φ (f p) (f' u) (f' v) := by
  have h : HasFDerivAt (fun q => Φ (f q)) ((fderiv ℝ Φ (f p)).comp f') p := hΦ.hasFDerivAt.comp p hf
  simp only [curvature, h.fderiv, ContinuousLinearMap.comp_apply]

theorem chern_comp {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
    [NormedSpace ℝ V'] {Φ : V → F →L[ℂ] F} {f : V' → V} {f' : V' →L[ℝ] V} {p : V'}
    (hΦ : DifferentiableAt ℝ Φ (f p)) (hf : HasFDerivAt f f' p) (u v : V') :
    chern (fun q => Φ (f q)) p u v = chern Φ (f p) (f' u) (f' v) := by
  rw [chern, chern, curvature_comp hΦ hf]

/-- The ground projection depends smoothly on the flux, for all divisors of degree `k`. -/
theorem flux_smooth (F2 : DbarL2Estimate) (R : RefSurface) (A : ℝ) (k : ℕ) : ∃ L₀ : ℝ,
    ∀ M : MagLine R A, L₀ ≤ M.L → ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [CompleteSpace F] (W : FockRep M.Space F) (N : ℕ) (a : closedForms R.X) (n : ℕ)
      (b : Fin n → closedForms R.X) (D : R.X →₀ ℕ), D.degree = k →
        ContDiff ℝ ∞ fun t : Fin n → ℝ => M.P W (a + ∑ i, t i • b i) D N := by
  obtain ⟨L₀, h⟩ := plot_smooth F2 R A k
  refine ⟨L₀, fun M hM F _ _ _ W N a n b D hD => ?_⟩
  have h1 := h M hM F W N a n 0 b (fun j => j.elim0) (fun j => j.elim0) D (by simpa using hD)
  have h2 : (univ : Set (Fin n → ℝ)) ×ˢ (univ.pi fun j : Fin 0 =>
      ((j.elim0 : OpenPartialHomeomorph R.X ℂ)).target) = univ := by
    ext x
    simp
  rw [h2, contDiffOn_univ] at h1
  have h3 := h1.comp (contDiff_prodMk_left (𝕜 := ℝ) (n := ∞) (F := Fin 0 → ℂ) 0)
  have h4 : (fun t : Fin n → ℝ => M.P W (a + ∑ i, t i • b i) D N) =
      M.plot W N a b (fun j : Fin 0 => j.elim0) D ∘ fun e => (e, 0) := by
    funext t
    simp [LineData.plot, divisor]
  rw [h4]
  exact h3

variable {R : RefSurface} {A : ℝ}

/-- The two directions of the flux as coordinates. -/
theorem pair_smooth {M : MagLine R A} (W : FockRep M.Space F) (N : ℕ) (a b b' : closedForms R.X)
    (D : R.X →₀ ℕ) (h : ContDiff ℝ ∞ fun t : Fin 2 → ℝ => M.P W (a + ∑ i, t i • ![b, b'] i) D N) :
    ContDiff ℝ ∞ fun t : ℝ × ℝ => M.P W (a + t.1 • b + t.2 • b') D N := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ × ℝ => ![t.1, t.2] := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact contDiff_fst
    · exact contDiff_snd
  have h2 : (fun t : ℝ × ℝ => M.P W (a + t.1 • b + t.2 • b') D N) =
      (fun t : Fin 2 → ℝ => M.P W (a + ∑ i, t i • ![b, b'] i) D N) ∘ fun t : ℝ × ℝ => ![t.1, t.2] := by
    funext t
    simp [Fin.sum_univ_two, add_assoc]
  rw [h2]
  exact h.comp h1

/-- The curvature in two coordinate directions of the flux. -/
theorem chern_plot {M : MagLine R A} (W : FockRep M.Space F) (N : ℕ) (a : closedForms R.X) {n k : ℕ}
    (b : Fin n → closedForms R.X) (χ : Fin k → OpenPartialHomeomorph R.X ℂ) (ζ : Fin k → ℂ)
    (h : DifferentiableAt ℝ (M.plot W N a b χ 0) (0, ζ)) (i i' : Fin n) :
    chern (M.plot W N a b χ 0) (0, ζ) (Pi.single i 1, 0) (Pi.single i' 1, 0) =
      M.chernAt W N a (divisor fun j => (χ j).symm (ζ j)) (b i) (b i') := by
  let f' : ℝ × ℝ →L[ℝ] (Fin n → ℝ) × (Fin k → ℂ) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((Pi.single i 1 : Fin n → ℝ), (0 : Fin k → ℂ))) +
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((Pi.single i' 1 : Fin n → ℝ), (0 : Fin k → ℂ)))
  let f : ℝ × ℝ → (Fin n → ℝ) × (Fin k → ℂ) := fun t => (0, ζ) + f' t
  have hf : HasFDerivAt f f' 0 := f'.hasFDerivAt.const_add _
  have hf0 : f 0 = (0, ζ) := by simp [f]
  have h1 := chern_comp (Φ := M.plot W N a b χ 0) (p := 0) (hf0 ▸ h) hf (1, 0) (0, 1)
  have h2 : (fun q => M.plot W N a b χ 0 (f q)) =
      fun t : ℝ × ℝ => M.P W (a + t.1 • b i + t.2 • b i') (divisor fun j => (χ j).symm (ζ j)) N := by
    funext t
    have h3 : ∑ l, (f t).1 l • b l = t.1 • b i + t.2 • b i' := by
      simp only [f, f', add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, zero_add, add_smul, Finset.sum_add_distrib, mul_smul]
      simp only [← Finset.smul_sum, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
    have h4 : (f t).2 = ζ := by simp [f, f']
    simp only [LineData.plot, h3, h4, add_zero, add_assoc]
  rw [LineData.chernAt, ← h2, h1, hf0]
  simp [f']

/-! ### Two flux loops -/

/-- **The commutator of two flux loops.** -/
theorem flux_loops_final (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (TU : TorusUniformization)
    (R : RefSurface) (A : ℝ) (k : ℕ) (b b' : closedForms R.X) (G G' : R.X → ℂ) (hG : IsGauge b G)
    (hG' : IsGauge b' G') (m : ℕ) :
    ∃ C L₀ : ℝ, ∀ M : MagLine R A, L₀ ≤ M.L → ∀ N : ℕ, M.Filled N k →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (W : FockRep M.Space F) (a : closedForms R.X) (D : R.X →₀ ℕ), D.degree = k →
      ∀ ψ ∈ M.ground W a D N, ∃ φ₁ φ₂ φ₁₂ φ₂₁ : F,
        M.Loop W N a D b G ψ φ₁ ∧ M.Loop W N a D b' G' φ₁ φ₂₁ ∧
        M.Loop W N a D b' G' ψ φ₂ ∧ M.Loop W N a D b G φ₂ φ₁₂ ∧
        ‖φ₁₂ - exp (2 * Real.pi * I * pairing R.h R.area b b' / 3) • φ₂₁‖ ≤ C / M.L ^ m * ‖ψ‖ := by
  obtain ⟨C, L₁, h₁⟩ := response_flux F2 KZ R A k (protected_all F2 KZ TU R A k) b b' m
  obtain ⟨L₂, h₂⟩ := rankStatement KZ R A k
  obtain ⟨L₃, h₃⟩ := flux_smooth F2 R A k
  refine ⟨2 * Real.pi * C, max L₁ (max L₂ L₃), fun M hM N hN F _ _ _ W a D hD ψ hψ => ?_⟩
  have hM₁ := (le_max_left _ _).trans hM
  have hM₂ := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hM₃ := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  have hfin : FiniteDimensional ℂ (M.ground W a D N) :=
    FiniteDimensional.of_finrank_pos (by rw [h₂ M hM₂ N hN F W a D hD]; positivity)
  have hs := pair_smooth W N a b b' D (h₃ M hM₃ F W N a 2 ![b, b'] D hD)
  have hsb : ContDiff ℝ 1 fun t : ℝ => M.P W (a + t • b) D N := by
    have h4 : (fun t : ℝ => M.P W (a + t • b) D N) =
        (fun t : ℝ × ℝ => M.P W (a + t.1 • b + t.2 • b') D N) ∘ fun t : ℝ => (t, (0 : ℝ)) := by
      funext t
      simp
    rw [h4]
    exact (hs.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
  have hsb' : ContDiff ℝ 1 fun t : ℝ => M.P W (a + t • b') D N := by
    have h4 : (fun t : ℝ => M.P W (a + t • b') D N) =
        (fun t : ℝ × ℝ => M.P W (a + t.1 • b + t.2 • b') D N) ∘ fun t : ℝ => ((0 : ℝ), t) := by
      funext t
      simp
    rw [h4]
    exact (hs.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  obtain ⟨U, -, hU⟩ := exists_loopOp W N a D hG hsb
  obtain ⟨U', -, hU'⟩ := exists_loopOp W N a D hG' hsb'
  have e₁ := (hU ⟨ψ, hψ⟩ _).2 rfl
  have e₂₁ := (hU' (U ⟨ψ, hψ⟩) _).2 rfl
  have e₂ := (hU' ⟨ψ, hψ⟩ _).2 rfl
  have e₁₂ := (hU (U' ⟨ψ, hψ⟩) _).2 rfl
  refine ⟨_, _, _, _, e₁, e₂₁, e₂, e₁₂, ?_⟩
  have h := loops_of_curv W N a D hG hG' (hs.of_le (by simp))
    (c := 1 / 3 * pairing R.h R.area b b') (ε := C / M.L ^ m)
    (fun t _ => h₁ M hM₁ N hN F W _ D hD) e₁ e₂₁ e₂ e₁₂
  have h5 : (2 * Real.pi * I * ((1 / 3 * pairing R.h R.area b b' : ℝ) : ℂ)) =
      2 * Real.pi * I * pairing R.h R.area b b' / 3 := by
    push_cast
    ring
  rw [h5] at h
  refine h.trans (le_of_eq ?_)
  ring

/-! ### A closed path around a resting pin -/

/-- The braid of a closed path `γ` and a resting point `y`. -/
def twoStrands (γ : Braid 1) (y : ℂ) (hy : y ∈ Metric.ball (0 : ℂ) 1)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, γ.x 0 t ≠ y) : Braid 2 where
  x := ![γ.x 0, fun _ => y]
  cont i := by
    fin_cases i
    · exact γ.cont 0
    · exact continuousOn_const
  corners := γ.corners
  smooth i t ht htc := by
    fin_cases i
    · exact γ.smooth 0 t ht htc
    · exact contDiffAt_const
  bdd := by
    obtain ⟨B, hB⟩ := γ.bdd
    refine ⟨max B 0, fun i t ht htc => ?_⟩
    fin_cases i
    · exact (hB 0 t ht htc).trans (le_max_left _ _)
    · simp
  mem i t ht := by
    fin_cases i
    · exact γ.mem 0 t ht
    · exact hy
  sep t ht i j hij := by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij (h t ht)
    · exact absurd hij.symm (h t ht)
    · rfl
  perm := by
    obtain ⟨σ, hσ⟩ := γ.perm
    refine ⟨1, fun i => ?_⟩
    fin_cases i
    · have h1 := hσ 0
      rw [Subsingleton.elim (σ 0) 0] at h1
      exact h1
    · rfl

theorem twoStrands_exponent (γ : Braid 1) (y : ℂ) (hy : y ∈ Metric.ball (0 : ℂ) 1)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, γ.x 0 t ≠ y) {n : ℤ} (hn : HasWinding (γ.x 0) y n) :
    (twoStrands γ y hy h).HasExponent (2 * n) := by
  obtain ⟨φ, h1, h2, h3⟩ := hn
  refine ⟨fun t => 2 * φ t, continuousOn_const.mul h1, fun t ht => ?_, ?_⟩
  · have h4 : Finset.Ioi (0 : Fin 2) = {1} := by decide
    have h5 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
    rw [Fin.prod_univ_two, h4, h5, Finset.prod_singleton, Finset.prod_empty, mul_one]
    change (γ.x 0 t - y) ^ 2 = _
    rw [h2 t ht, ← Complex.exp_nat_mul]
    norm_num
  · push_cast
    linear_combination 2 * h3

theorem winding_ne {γ : ℝ → ℂ} {y : ℂ} {n : ℤ} (h : HasWinding γ y n) :
    ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ y := by
  obtain ⟨φ, -, h2, -⟩ := h
  intro t ht h3
  exact exp_ne_zero (φ t) (by rw [← h2 t ht, h3, sub_self])

/-- Uniform bounds for the braids of a path around the points of a compact set. -/
theorem exists_within_two (γ : Braid 1) {K : Set ℂ} (hK : IsCompact K) (hKb : K ⊆ Metric.ball 0 1)
    (h : ∀ y ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, γ.x 0 t ≠ y) : ∃ s₀ ρ₀ B : ℝ, 0 < s₀ ∧ ρ₀ < 1 ∧
      ∀ (y : ℂ) (hy : y ∈ K), (twoStrands γ y (hKb hy) (h y hy)).Within s₀ ρ₀ B := by
  obtain ⟨B, hB⟩ := γ.bdd
  -- the largest modulus
  have hc : IsCompact ((γ.x 0 '' Icc 0 1) ∪ K) := (isCompact_Icc.image_of_continuousOn (γ.cont 0)).union hK
  have hcb : (γ.x 0 '' Icc 0 1) ∪ K ⊆ Metric.ball 0 1 := by
    rintro z (⟨t, ht, rfl⟩ | hz)
    · exact γ.mem 0 t ht
    · exact hKb hz
  have hne : ((γ.x 0 '' Icc 0 1) ∪ K).Nonempty := ⟨γ.x 0 0, .inl ⟨0, by simp, rfl⟩⟩
  obtain ⟨z₀, hz₀, hmax⟩ := hc.exists_isMaxOn hne continuous_norm.continuousOn
  have hρ : ‖z₀‖ < 1 := by simpa using hcb hz₀
  -- the smallest distance
  have hd : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ y ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, s₀ ≤ ‖γ.x 0 t - y‖ := by
    have hdis : Disjoint (γ.x 0 '' Icc 0 1) K := by
      rw [Set.disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ hy
      exact h _ hy t ht rfl
    obtain ⟨r, hr, hr'⟩ := (isCompact_Icc.image_of_continuousOn (γ.cont 0)).exists_thickening_subset_open
      hK.isClosed.isOpen_compl hdis.subset_compl_right
    refine ⟨r, hr, fun y hy t ht => ?_⟩
    by_contra h1
    push Not at h1
    refine hr' (Metric.mem_thickening_iff.2 ⟨γ.x 0 t, ⟨t, ht, rfl⟩, ?_⟩) hy
    rwa [dist_comm, dist_eq_norm]
  obtain ⟨s₀, hs, hs'⟩ := hd
  refine ⟨s₀, ‖z₀‖, max B 0, hs, hρ, fun y hy => ⟨fun t ht => ⟨fun i => ?_, fun i j hij => ?_⟩,
    fun i t ht htc => ?_⟩⟩
  · fin_cases i
    · exact hmax (.inl ⟨t, ht, rfl⟩)
    · exact hmax (.inr hy)
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hs' y hy t ht
    · have := hs' y hy t ht
      rw [norm_sub_rev] at this
      exact this
    · exact absurd rfl hij
  · fin_cases i
    · exact (hB 0 t ht htc).trans (le_max_left _ _)
    · change ‖deriv (fun _ : ℝ => y) t‖ ≤ _
      simp

/-! ### The response -/

/-- The covariant derivative of an occupation far from a moving pin, for ordered pins. -/
theorem occupation_deriv {M : MagLine R A} (W : FockRep M.Space F) (N : ℕ) (a : closedForms R.X) {n k : ℕ}
    (b : Fin n → closedForms R.X) (χ : Fin k → OpenPartialHomeomorph R.X ℂ) (ζ : Fin k → ℂ) (j : Fin k)
    (h : DifferentiableAt ℝ (M.plot W N a b χ 0) (0, ζ)) (T : F →L[ℂ] F) (ξ : ℂ) :
    let Z := ∑ l ∈ Finset.univ.erase j, Finsupp.single ((χ l).symm (ζ l)) 1
    let P := fun ζ' => M.P W a (Finsupp.single ((χ j).symm ζ') 1 + Z) N
    M.plot W N a b χ 0 (0, ζ) = P (ζ j) ∧
      fderiv ℝ (fun p => M.plot W N a b χ 0 p * T * M.plot W N a b χ 0 p) (0, ζ) (0, Pi.single j ξ) =
        fderiv ℝ (fun p => P p * T * P p) (ζ j) ξ := by
  intro Z P
  let f' : ℂ →L[ℝ] (Fin n → ℝ) × (Fin k → ℂ) :=
    (ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin k → ℂ)).comp (ContinuousLinearMap.single ℝ (fun _ => ℂ) j)
  let f : ℂ → (Fin n → ℝ) × (Fin k → ℂ) := fun ζ' => (0, ζ) + f' (ζ' - ζ j)
  have hf0 : f (ζ j) = (0, ζ) := by simp [f]
  have hf : HasFDerivAt f f' (ζ j) := by
    have h1 : HasFDerivAt (fun ζ' : ℂ => ζ' - ζ j) (ContinuousLinearMap.id ℝ ℂ) (ζ j) :=
      (hasFDerivAt_id _).sub_const _
    exact (f'.hasFDerivAt.comp (ζ j) h1).const_add _
  have h2 : ∀ ζ', M.plot W N a b χ 0 (f ζ') = P ζ' := by
    intro ζ'
    have h3 : (f ζ').1 = 0 := by simp [f, f']
    have h4 : (f ζ').2 = Function.update ζ j ζ' := by
      funext l
      by_cases hl : l = j
      · subst hl
        simp [f, f']
      · simp [f, f', hl]
    simp only [LineData.plot, h3, h4, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, P, Z, divisor]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
    congr 2
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  refine ⟨by rw [← hf0, h2], ?_⟩
  have h5 : DifferentiableAt ℝ (fun p => M.plot W N a b χ 0 p * T * M.plot W N a b χ 0 p) (f (ζ j)) := by
    rw [hf0]
    exact (h.mul_const T).mul h
  have h6 := h5.hasFDerivAt.comp (ζ j) hf
  have h7 : ((fun p => M.plot W N a b χ 0 p * T * M.plot W N a b χ 0 p) ∘ f) = fun p => P p * T * P p := by
    funext ζ'
    simp only [Function.comp_apply, h2]
  rw [h7] at h6
  rw [h6.fderiv, hf0]
  rfl

/-- **The response** (Proposition 8.2). -/
theorem response_final (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (TU : TorusUniformization)
    (R : RefSurface) (A : ℝ) (k n : ℕ) (b : Fin n → closedForms R.X) (χ : Fin k → OpenPartialHomeomorph R.X ℂ)
    (hχ : ∀ j, HolChart (χ j)) (K : Fin k → Set ℂ) (hK : ∀ j, IsCompact (K j))
    (hKχ : ∀ j, K j ⊆ (χ j).target) (K' : Set R.X) (hK' : IsCompact K') (m : ℕ) :
    ∃ C L₀ : ℝ, ∀ M : MagLine R A, L₀ ≤ M.L → ∀ N : ℕ, M.Filled N k →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (W : FockRep M.Space F) (a : closedForms R.X) (ζ : Fin k → ℂ), (∀ j, ζ j ∈ K j) →
      let D := divisor fun j => (χ j).symm (ζ j)
      let Φ := M.plot W N a b χ 0
      (∀ u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖curvature Φ (0, ζ) u v -
        (M.tr W a D N (curvature Φ (0, ζ) u v) / 3 ^ R.g) • M.P W a D N‖ ≤ C / M.L ^ m) ∧
      (∀ i i', ‖chern Φ (0, ζ) (Pi.single i 1, 0) (Pi.single i' 1, 0) +
        ((1 / 3 * pairing R.h R.area (b i) (b i') : ℝ) : ℂ) • M.P W a D N‖ ≤ C / M.L ^ m) ∧
      (∀ j l, Disjoint ((χ j).symm '' K j) ((χ l).symm '' K l) → ∀ ξ ξ' : ℂ, ‖ξ‖ ≤ 1 → ‖ξ'‖ ≤ 1 →
        ‖curvature Φ (0, ζ) (0, Pi.single j ξ) (0, Pi.single l ξ')‖ ≤ C / M.L ^ m) ∧
      ∀ j, Disjoint ((χ j).symm '' K j) K' → ∀ c ∈ K', ∀ e : M.Space, M.IsEval a c e → ∀ ξ : ℂ, ‖ξ‖ ≤ 1 →
        ‖Φ (0, ζ) * fderiv ℝ (fun p => Φ p * (W.cr ((‖e‖⁻¹ : ℂ) • e) * W.a ((‖e‖⁻¹ : ℂ) • e)) * Φ p)
          (0, ζ) (0, Pi.single j ξ) * Φ (0, ζ)‖ ≤ C / M.L ^ m := by
  have hp := protected_all F2 KZ TU R A k
  obtain ⟨C₁, L₁, h₁⟩ := response_pins F2 KZ R A k n hp b χ hχ K hK hKχ m
  choose C₂ L₂ h₂ using fun i i' => response_flux F2 KZ R A k hp (b i) (b i') m
  obtain ⟨L₃, h₃⟩ := plot_smooth F2 R A k
  have h₄ : ∀ j : Fin k, ∃ C L₀ : ℝ, Disjoint ((χ j).symm '' K j) K' → ∀ M : MagLine R A, L₀ ≤ M.L →
      ∀ N : ℕ, M.Filled N k → ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
        [CompleteSpace F] (W : FockRep M.Space F) (a : closedForms R.X) (Z : R.X →₀ ℕ),
        1 + Z.degree = k → ∀ ζ ∈ K j, ∀ c ∈ K', ∀ e : M.Space, M.IsEval a c e → ∀ (ξ : ℂ), ‖ξ‖ ≤ 1 →
          let P := fun ζ => M.P W a (Finsupp.single ((χ j).symm ζ) 1 + Z) N
          ‖P ζ * fderiv ℝ (fun p => P p * (W.cr ((‖e‖⁻¹ : ℂ) • e) * W.a ((‖e‖⁻¹ : ℂ) • e)) * P p) ζ ξ *
            P ζ‖ ≤ C / M.L ^ m := by
    intro j
    by_cases hd : Disjoint ((χ j).symm '' K j) K'
    swap
    · exact ⟨0, 0, fun h => absurd h hd⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := j.pos; omega⟩
    obtain ⟨C, L₀, h⟩ := response_remote F2 KZ R A k' (χ j) (hχ j) (K j) (hK j) (hKχ j) K' hK' hd m
    refine ⟨4 * C, L₀, fun _ M hM N hN F _ _ _ W a Z hZ ζ hζ c hc e he ξ hξ => ?_⟩
    intro P
    have hZ' : Z.degree = k' := by omega
    obtain ⟨h5, -, -⟩ := h M hM N hN F W a Z hZ' ζ hζ c hc e he 0 0 (by simp) (by simp)
    set t : ℂ := ((‖e‖⁻¹ / 2 : ℝ) : ℂ) with ht
    have ht1 : ‖t‖ ≤ 1 := by
      rw [ht, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [h5]
    obtain ⟨-, -, h6⟩ := h M hM N hN F W a Z hZ' ζ hζ c hc e he t ξ ht1 hξ
    have h7 : ((‖e‖⁻¹ : ℂ) • e) = (2 : ℂ) • (t • e) := by
      rw [smul_smul, ht]
      push_cast
      congr 1
      ring
    have h8 : W.cr ((‖e‖⁻¹ : ℂ) • e) * W.a ((‖e‖⁻¹ : ℂ) • e) = (4 : ℂ) • (W.cr (t • e) * W.a (t • e)) := by
      have h9 : W.a ((2 : ℂ) • (t • e)) = (2 : ℂ) • W.a (t • e) := by
        rw [LinearMap.map_smulₛₗ, Complex.conj_ofNat]
      have h10 : W.cr ((2 : ℂ) • (t • e)) = (2 : ℂ) • W.cr (t • e) := by
        rw [FockRep.cr, FockRep.cr, h9, map_smulₛₗ, Complex.conj_ofNat]
      rw [h7, h9, h10, smul_mul_smul_comm]
      norm_num
    have h11 : (fun p => P p * (W.cr ((‖e‖⁻¹ : ℂ) • e) * W.a ((‖e‖⁻¹ : ℂ) • e)) * P p) =
        fun p => (4 : ℂ) • (P p * (W.cr (t • e) * W.a (t • e)) * P p) := by
      funext p
      rw [h8, mul_smul_comm, smul_mul_assoc]
    have h12 : fderiv ℝ (fun p => (4 : ℂ) • (P p * (W.cr (t • e) * W.a (t • e)) * P p)) ζ ξ =
        (4 : ℂ) • fderiv ℝ (fun p => P p * (W.cr (t • e) * W.a (t • e)) * P p) ζ ξ := by
      rw [show (fun p => (4 : ℂ) • (P p * (W.cr (t • e) * W.a (t • e)) * P p)) =
        (4 : ℂ) • fun p => P p * (W.cr (t • e) * W.a (t • e)) * P p from rfl, fderiv_const_smul_field]
      rfl
    rw [h11, h12, mul_smul_comm, smul_mul_assoc, norm_smul, mul_div_assoc]
    refine mul_le_mul (by simp) h6 (norm_nonneg _) (by norm_num)
  choose C₄ L₄ h₄ using h₄
  refine ⟨|C₁| + (∑ i, ∑ i', |C₂ i i'|) + ∑ j, |C₄ j|,
    |L₁| + (∑ i, ∑ i', |L₂ i i'|) + |L₃| + ∑ j, |L₄ j|, fun M hM N hN F _ _ _ W a ζ hζ => ?_⟩
  have e₂ (f : Fin n → Fin n → ℝ) (i i' : Fin n) : |f i i'| ≤ ∑ i, ∑ i', |f i i'| :=
    (Finset.single_le_sum (f := fun i' => |f i i'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i')).trans
      (Finset.single_le_sum (f := fun i => ∑ i', |f i i'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have e₄ (f : Fin k → ℝ) (j : Fin k) : |f j| ≤ ∑ j, |f j| :=
    Finset.single_le_sum (f := fun j => |f j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have p₁ := abs_nonneg L₁
  have p₂ : 0 ≤ ∑ i, ∑ i', |L₂ i i'| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have p₃ := abs_nonneg L₃
  have p₄ : 0 ≤ ∑ j, |L₄ j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have q₁ := abs_nonneg C₁
  have q₂ : 0 ≤ ∑ i, ∑ i', |C₂ i i'| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have q₄ : 0 ≤ ∑ j, |C₄ j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hLm : 0 < M.L ^ m := pow_pos M.L_pos m
  have up {c c' x : ℝ} (hx : x ≤ c / M.L ^ m) (hc : c ≤ c') : x ≤ c' / M.L ^ m :=
    hx.trans (div_le_div_of_nonneg_right hc hLm.le)
  have hdeg : (divisor fun j => (χ j).symm (ζ j)).degree = k := by simp [divisor]
  have hmem : ((0 : Fin n → ℝ), ζ) ∈ (univ : Set (Fin n → ℝ)) ×ˢ (univ.pi fun j => (χ j).target) :=
    ⟨mem_univ _, fun j _ => hKχ j (hζ j)⟩
  have hopen : IsOpen ((univ : Set (Fin n → ℝ)) ×ˢ (univ.pi fun j => (χ j).target)) :=
    isOpen_univ.prod (isOpen_set_pi finite_univ fun j _ => (χ j).open_target)
  have hdiff : DifferentiableAt ℝ (M.plot W N a b χ 0) (0, ζ) :=
    ((h₃ M (by linarith [le_abs_self L₃]) F W N a n k b χ hχ 0 (by simp)).contDiffAt
      (hopen.mem_nhds hmem)).differentiableAt (by simp)
  obtain ⟨r₁, r₃⟩ := h₁ M (by linarith [le_abs_self L₁]) N hN F W a ζ hζ
  refine ⟨fun u v hu hv => up (r₁ u v hu hv) (by linarith [le_abs_self C₁]), fun i i' => ?_,
    fun j l hd ξ ξ' hξ hξ' => up (r₃ j l hd ξ ξ' hξ hξ') (by linarith [le_abs_self C₁]),
    fun j hd c hc e he ξ hξ => ?_⟩
  · rw [chern_plot W N a b χ ζ hdiff i i']
    exact up (h₂ i i' M (by linarith [le_abs_self (L₂ i i'), e₂ L₂ i i']) N hN F W a _ hdeg)
      (by linarith [le_abs_self (C₂ i i'), e₂ C₂ i i'])
  · obtain ⟨g₁, g₂⟩ := occupation_deriv W N a b χ ζ j hdiff
      (W.cr ((‖e‖⁻¹ : ℂ) • e) * W.a ((‖e‖⁻¹ : ℂ) • e)) ξ
    rw [g₂, g₁]
    refine up (h₄ j hd M (by linarith [le_abs_self (L₄ j), e₄ L₄ j]) N hN F W a _ ?_ (ζ j) (hζ j) c hc e he
      ξ hξ) (by linarith [le_abs_self (C₄ j), e₄ C₄ j])
    have := j.pos
    simp
    omega

/-! ### Braiding -/

/-- **Braiding** (Theorem 9.3). -/
theorem braiding_final (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (TU : TorusUniformization)
    (R : RefSurface) (A : ℝ) (k n : ℕ) (χ : OpenPartialHomeomorph R.X ℂ) (hχ : HolChart χ)
    (hdisc : χ.target = Metric.ball 0 1) (β : Braid n) (b : ℤ) (hb : β.HasExponent b) (m : ℕ) :
    ∃ C L₀ : ℝ, ∀ M : MagLine R A, L₀ ≤ M.L → ∀ N : ℕ, M.Filled N k →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (W : FockRep M.Space F) (a : closedForms R.X) (Y Z : R.X →₀ ℕ), n + Y.degree = k →
      1 + Z.degree = k → (∀ q ∈ Y.support, q ∉ χ.source) → (∀ q ∈ Z.support, q ∉ χ.source) →
      ∃ α, M.IsCalibration W N a χ Z α ∧
      ∀ α, M.IsCalibration W N a χ Z α →
      ∀ ψ₀ ∈ M.ground W a (divisor (fun i => χ.symm (β.x i 0)) + Y) N, ∃ ψ : ℝ → F, ψ 0 = ψ₀ ∧
        IsParallel (fun t => M.P W a (divisor (fun i => χ.symm (β.x i t)) + Y) N) ψ ∧
        ‖ψ 1 - (exp (I * Real.pi * b / 3) *
          exp (2 * Real.pi * I * ∑ i, ∫ t in (0 : ℝ)..1, α (β.x i t) (deriv (β.x i) t))) • ψ₀‖ ≤
            C / M.L ^ m * ‖ψ₀‖ := by
  obtain ⟨s₀, ρ₀, B, hs, hρ, hβ⟩ := β.exists_within
  obtain ⟨C, L₀, h⟩ := braiding_of_protected F2 KZ R A (fun k' => protected_all F2 KZ TU R A k') k n χ hχ
    hdisc (B := B) hs hρ m
  exact ⟨C, L₀, h β b hβ hb⟩

/-- A coordinate disc is not the whole surface. -/
theorem exists_off (R : RefSurface) (χ : OpenPartialHomeomorph R.X ℂ) (hdisc : χ.target = Metric.ball 0 1) :
    ∃ q, q ∉ χ.source := by
  by_contra h
  push Not at h
  have h1 : IsCompact χ.source := by
    rw [show χ.source = univ from eq_univ_of_forall h]
    exact isCompact_univ
  have h2 : IsCompact (Metric.ball (0 : ℂ) 1) := by
    rw [← hdisc, ← χ.image_source_eq_target]
    exact h1.image_of_continuousOn χ.continuousOn
  have h3 : closure (Metric.ball (0 : ℂ) 1) = Metric.ball 0 1 := h2.isClosed.closure_eq
  rw [closure_ball _ one_ne_zero] at h3
  have h4 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [← h3]
    simp
  simp at h4

/-- **A circuit around a second pin** (Theorem 9.3, last statement). -/
theorem circuit_final (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (TU : TorusUniformization)
    (R : RefSurface) (A : ℝ) (k : ℕ) (χ : OpenPartialHomeomorph R.X ℂ) (hχ : HolChart χ)
    (hdisc : χ.target = Metric.ball 0 1) (γ : Braid 1) (K₀ K₁ : Set ℂ) (hK₀ : IsCompact K₀)
    (hK₁ : IsCompact K₁) (hKb₀ : K₀ ⊆ Metric.ball 0 1) (hKb₁ : K₁ ⊆ Metric.ball 0 1) (n : ℤ)
    (h₀ : ∀ y ∈ K₀, HasWinding (γ.x 0) y n) (h₁ : ∀ y ∈ K₁, HasWinding (γ.x 0) y (n + 1)) (m : ℕ) :
    ∃ C L₀ : ℝ, ∀ M : MagLine R A, L₀ ≤ M.L → ∀ N : ℕ, M.Filled N k →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (W : FockRep M.Space F) (a : closedForms R.X) (Y : R.X →₀ ℕ), 2 + Y.degree = k →
      (∀ q ∈ Y.support, q ∉ χ.source) → ∀ y₀ ∈ K₀, ∀ y₁ ∈ K₁,
      let path (y : ℂ) (t : ℝ) : F →L[ℂ] F :=
        M.P W a (Finsupp.single (χ.symm (γ.x 0 t)) 1 + Finsupp.single (χ.symm y) 1 + Y) N
      ∃ z : ℂ, ‖z‖ = 1 ∧ (∀ ψ, IsParallel (path y₀) ψ → ‖ψ 1 - z • ψ 0‖ ≤ C / M.L ^ m * ‖ψ 0‖) ∧
        ∀ ψ, IsParallel (path y₁) ψ →
          ‖ψ 1 - (exp (2 * Real.pi * I / 3) * z) • ψ 0‖ ≤ C / M.L ^ m * ‖ψ 0‖ := by
  classical
  have hp := fun k' => protected_all F2 KZ TU R A k'
  have ne₀ : ∀ y ∈ K₀, ∀ t ∈ Icc (0 : ℝ) 1, γ.x 0 t ≠ y := fun y hy => winding_ne (h₀ y hy)
  have ne₁ : ∀ y ∈ K₁, ∀ t ∈ Icc (0 : ℝ) 1, γ.x 0 t ≠ y := fun y hy => winding_ne (h₁ y hy)
  obtain ⟨s₀, ρ₀, B₀, hs₀, hρ₀, w₀⟩ := exists_within_two γ hK₀ hKb₀ ne₀
  obtain ⟨s₁, ρ₁, B₁, hs₁, hρ₁, w₁⟩ := exists_within_two γ hK₁ hKb₁ ne₁
  obtain ⟨C₀, L₀, H₀⟩ := braiding_of_protected F2 KZ R A hp k 2 χ hχ hdisc (B := B₀) hs₀ hρ₀ m
  obtain ⟨C₁, L₁, H₁⟩ := braiding_of_protected F2 KZ R A hp k 2 χ hχ hdisc (B := B₁) hs₁ hρ₁ m
  obtain ⟨q, hq⟩ := exists_off R χ hdisc
  obtain ⟨Lr, hr⟩ := rankStatement KZ R A k
  refine ⟨max C₀ C₁, max (max L₀ L₁) Lr, fun M hM' N hN F _ _ _ W a Y hY hYs y₀ hy₀ y₁ hy₁ => ?_⟩
  intro path
  have hM := (le_max_left _ _).trans hM'
  have hMr := (le_max_right _ _).trans hM'
  have hLm : 0 < M.L ^ m := pow_pos M.L_pos m
  -- the other pins for the calibration
  have hZ : 1 + (Y + Finsupp.single q 1).degree = k := by
    simp
    omega
  have hZs : ∀ q' ∈ (Y + Finsupp.single q 1).support, q' ∉ χ.source := by
    intro q' hq'
    rcases Finset.mem_union.1 (Finsupp.support_add hq') with h | h
    · exact hYs q' h
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]
      exact hq
  obtain ⟨α, hα, -⟩ := H₀ _ _ (w₀ y₀ hy₀) (twoStrands_exponent γ y₀ (hKb₀ hy₀) (ne₀ y₀ hy₀) (h₀ y₀ hy₀)) M
    ((le_max_left _ _).trans hM) N hN F W a Y _ hY hZ hYs hZs
  set v : ℝ := ∫ t in (0 : ℝ)..1, α (γ.x 0 t) (deriv (γ.x 0) t) with hv
  -- one statement for both places
  have key : ∀ (y : ℂ) (C : ℝ) (l : ℤ), C ≤ max C₀ C₁ →
      (∀ ψ₀ ∈ M.ground W a (divisor (fun i => χ.symm ((![γ.x 0, fun _ => y] : Fin 2 → ℝ → ℂ) i 0)) + Y) N,
        ∃ ψ : ℝ → F, ψ 0 = ψ₀ ∧ IsParallel
          (fun t => M.P W a (divisor (fun i => χ.symm ((![γ.x 0, fun _ => y] : Fin 2 → ℝ → ℂ) i t)) + Y) N) ψ ∧
        ‖ψ 1 - (exp (I * Real.pi * ((2 * l : ℤ) : ℂ) / 3) * exp (2 * Real.pi * I * ((∑ i : Fin 2,
          ∫ t in (0 : ℝ)..1, α ((![γ.x 0, fun _ => y] : Fin 2 → ℝ → ℂ) i t)
            (deriv ((![γ.x 0, fun _ => y] : Fin 2 → ℝ → ℂ) i) t) : ℝ) : ℂ))) • ψ₀‖ ≤ C / M.L ^ m * ‖ψ₀‖) →
      ∀ ψ, IsParallel (path y) ψ →
        ‖ψ 1 - (exp (2 * Real.pi * I * l / 3) * exp (2 * Real.pi * I * v)) • ψ 0‖ ≤
          max C₀ C₁ / M.L ^ m * ‖ψ 0‖ := by
    intro y C l hC h ψ hψ
    have e₁ : ∀ t, M.P W a (divisor (fun i => χ.symm ((![γ.x 0, fun _ => y] : Fin 2 → ℝ → ℂ) i t)) + Y) N =
        path y t := by
      intro t
      simp only [divisor, Fin.sum_univ_two, path]
      rfl
    have hstar : ∀ t ∈ Icc (0 : ℝ) 1, IsStarProjection (path y t) := fun t _ => isStarProjection_starProjection
    have hfix := hψ.2.1 0 (by simp)
    have hcl : ψ 0 ∈ (M.ground W a (divisor (fun i =>
        χ.symm ((![γ.x 0, fun _ => y] : Fin 2 → ℝ → ℂ) i 0)) + Y) N).topologicalClosure := by
      rw [← e₁ 0] at hfix
      exact Submodule.starProjection_eq_self_iff.1 hfix
    have hrank : FiniteDimensional ℂ (M.ground W a (divisor (fun i =>
        χ.symm ((![γ.x 0, fun _ => y] : Fin 2 → ℝ → ℂ) i 0)) + Y) N) := by
      have hD : (divisor (fun i => χ.symm ((![γ.x 0, fun _ => y] : Fin 2 → ℝ → ℂ) i 0)) + Y).degree = k := by
        simp [divisor, hY]
      exact FiniteDimensional.of_finrank_pos (by rw [hr M hMr N hN F W a _ hD]; positivity)
    rw [(Submodule.closed_of_finiteDimensional _).submodule_topologicalClosure_eq] at hcl
    obtain ⟨ψ', h1, h2, h3⟩ := h _ hcl
    simp only [e₁] at h2
    have h4 := (hψ.sub h2 1).norm_eq hstar 1 (by simp)
    simp only [one_smul, h1, sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at h4
    rw [h4]
    have h5 : ∑ i : Fin 2, ∫ t in (0 : ℝ)..1, α ((![γ.x 0, fun _ => y] : Fin 2 → ℝ → ℂ) i t)
        (deriv ((![γ.x 0, fun _ => y] : Fin 2 → ℝ → ℂ) i) t) = v := by
      rw [Fin.sum_univ_two, hv]
      simp
    rw [h5] at h3
    have h6 : I * Real.pi * ((2 * l : ℤ) : ℂ) / 3 = 2 * Real.pi * I * l / 3 := by
      push_cast
      ring
    rw [h6] at h3
    refine h3.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC hLm.le) (norm_nonneg _))
  refine ⟨exp (2 * Real.pi * I * n / 3) * exp (2 * Real.pi * I * v), ?_, ?_, ?_⟩
  · rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
    simp
  · refine key y₀ C₀ n (le_max_left _ _) ?_
    exact (H₀ _ _ (w₀ y₀ hy₀) (twoStrands_exponent γ y₀ (hKb₀ hy₀) (ne₀ y₀ hy₀) (h₀ y₀ hy₀)) M
      ((le_max_left _ _).trans hM) N hN F W a Y _ hY hZ hYs hZs).choose_spec.2 α hα
  · have h := key y₁ C₁ (n + 1) (le_max_right _ _)
      ((H₁ _ _ (w₁ y₁ hy₁) (twoStrands_exponent γ y₁ (hKb₁ hy₁) (ne₁ y₁ hy₁) (h₁ y₁ hy₁)) M
        ((le_max_right _ _).trans hM) N hN F W a Y _ hY hZ hYs hZs).choose_spec.2 α hα)
    have h7 : exp (2 * Real.pi * I * ((n + 1 : ℤ) : ℂ) / 3) * exp (2 * Real.pi * I * v) =
        exp (2 * Real.pi * I / 3) * (exp (2 * Real.pi * I * n / 3) * exp (2 * Real.pi * I * v)) := by
      rw [← mul_assoc, ← Complex.exp_add (2 * Real.pi * I / 3)]
      push_cast
      congr 2
      ring
    rw [h7] at h
    exact h

/-! ### The charge -/

/-- The lowest level is finite dimensional at large `L`. -/
theorem finite_level (A : ℝ) : ∃ L₀ : ℝ, ∀ (R : RefSurface) (M : MagLine R A), L₀ ≤ M.L →
    ∀ a : closedForms R.X, FiniteDimensional ℂ (M.U a) := by
  refine ⟨1, fun R M hL1 a => ?_⟩
  obtain ⟨T⟩ := M.toLineData.exists_twist a
  obtain ⟨C, hC⟩ := exists_sup_le M.isArea M.geom (pow_pos M.L_pos 2) hL1 T.M'.w
    (T.curv _ 1 1 M.curv) (r := M.L ^ 2 / (2 * Real.pi)) (div_pos (pow_pos M.L_pos 2) (by positivity))
  refine Solve.finite_U M.toLineData a T (OfLine.finite_of_bound T.M'.w M.ν (C := C) fun s x => ?_)
  rw [M.ν_eq]
  exact hC s x

/-- **The charge of one pin** (Corollary 10.1). -/
theorem charge_final (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (TU : TorusUniformization)
    (R : RefSurface) (A : ℝ) (k : ℕ) (Z : Set R.X) (hZ : MeasurableSet Z) (K K₁ K₂ : Set R.X)
    (hK : IsCompact K) (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hKZ : K ⊆ interior Z)
    (hK₁Z : K₁ ⊆ (closure Z)ᶜ) (hK₂Z : K₂ ⊆ (closure Z)ᶜ) (hd : Disjoint K₁ K₂) (m : ℕ) :
    ∃ C L₀ : ℝ, ∀ M : MagLine R A, L₀ ≤ M.L → ∀ N : ℕ, M.Filled N k →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (W : FockRep M.Space F) (a : closedForms R.X) (x x' : R.X) (Y : R.X →₀ ℕ),
      x ∈ K → x' ∈ K₁ → (∀ q ∈ Y.support, q ∈ K₂) → 1 + Y.degree = k →
      ∃ (n : ℕ) (e : OrthonormalBasis (Fin n) ℂ (M.U a)),
        ∀ ψ ∈ M.ground W a (Finsupp.single x 1 + Y) N, ∀ ψ' ∈ M.ground W a (Finsupp.single x' 1 + Y) N,
          ‖ψ‖ = 1 → ‖ψ'‖ = 1 →
          ‖⟪ψ', M.count W Z (fun i => (e i : M.Space)) ψ'⟫_ℂ -
            ⟪ψ, M.count W Z (fun i => (e i : M.Space)) ψ⟫_ℂ - 1 / 3‖ ≤ C / M.L ^ m := by
  have hp := fun k' => protected_all F2 KZ TU R A k'
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨0, 0, fun M _ N _ F _ _ _ W a x x' Y _ _ _ h => absurd h (by omega)⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨C₁, L₁, h₁⟩ := rho_props F2 KZ R A (k' + 1) (hp _) m
  obtain ⟨C₂, L₂, h₂⟩ := deficit F2 KZ R A k' hp Z K K₁ K₂ hZ hK hK₁ hK₂ hKZ hK₁Z hK₂Z hd m
  obtain ⟨L₃, h₃⟩ := finite_level A
  refine ⟨2 * C₁ + C₂, max L₁ (max L₂ L₃), fun M hM N hN F _ _ _ W a x x' Y hx hx' hY hdeg => ?_⟩
  have hM₁ := (le_max_left _ _).trans hM
  have hM₂ := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hM₃ := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  have hfin := h₃ R M hM₃ a
  refine ⟨_, stdOrthonormalBasis ℂ (M.U a), fun ψ hψ ψ' hψ' n₁ n₁' => ?_⟩
  have hD : (Finsupp.single x 1 + Y).degree = k' + 1 := by simp; omega
  have hD' : (Finsupp.single x' 1 + Y).degree = k' + 1 := by simp; omega
  obtain ⟨a₁, a₂, -, a₃⟩ := h₁ M hM₁ N hN F W a _ hD
  obtain ⟨b₁, b₂, -, b₃⟩ := h₁ M hM₁ N hN F W a _ hD'
  have c₁ := a₃ _ (stdOrthonormalBasis ℂ (M.U a)) Z hZ ψ hψ n₁
  have c₂ := b₃ _ (stdOrthonormalBasis ℂ (M.U a)) Z hZ ψ' hψ' n₁'
  have c₃ := h₂ M hM₂ N hN F W a _ hD x x' Y hx hx' hY (by omega)
  have : IsFiniteMeasure M.ν := SurfNet.finite_ν M
  have int {D : R.X →₀ ℕ} (hm : Measurable (M.rho W N a (3 ^ R.g) D))
      (hb : ∀ y, 0 ≤ M.rho W N a (3 ^ R.g) D y ∧ M.rho W N a (3 ^ R.g) D y ≤ C₁) :
      Integrable (M.rho W N a (3 ^ R.g) D) (M.ν.restrict Z) :=
    Integrable.of_bound hm.aestronglyMeasurable C₁ (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (hb y).1]
      exact (hb y).2)
  rw [integral_sub (int b₁ b₂) (int a₁ a₂)] at c₃
  set I₁ := ∫ y in Z, M.rho W N a (3 ^ R.g) (Finsupp.single x 1 + Y) y ∂M.ν
  set I₂ := ∫ y in Z, M.rho W N a (3 ^ R.g) (Finsupp.single x' 1 + Y) y ∂M.ν
  set u := ⟪ψ, M.count W Z (fun i => (stdOrthonormalBasis ℂ (M.U a) i : M.Space)) ψ⟫_ℂ
  set u' := ⟪ψ', M.count W Z (fun i => (stdOrthonormalBasis ℂ (M.U a) i : M.Space)) ψ'⟫_ℂ
  have c₄ : ‖((I₂ - I₁ - 1 / 3 : ℝ) : ℂ)‖ ≤ C₂ / M.L ^ m := by
    rw [Complex.norm_real]
    exact c₃
  have c₅ : u' - u - 1 / 3 = (u' - I₂) - (u - I₁) + ((I₂ - I₁ - 1 / 3 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [c₅]
  calc _ ≤ ‖u' - I₂‖ + ‖u - I₁‖ + ‖((I₂ - I₁ - 1 / 3 : ℝ) : ℂ)‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ C₁ / M.L ^ m + C₁ / M.L ^ m + C₂ / M.L ^ m := add_le_add (add_le_add c₂ c₁) c₄
    _ = (2 * C₁ + C₂) / M.L ^ m := by ring

end LaughlinBerry
