-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.FluxCurv

@[expose] public section

/-!
# Small displacements of the pins

If all pins move by a physical distance of at most `η`, the ground projection and the curvature in the
directions of the flux change by at most `C √η`.

The Hamiltonian changes by a sum of operators `v j` of strength `η` at the pins. The ground projections are
separated by a gap, so they change by `C η`. The generators of the flux are time averages; the evolution of
a term at the cell `x` changes by the integral of its commutators with the `v j`, which is at most
`C η / L` times a rapidly decreasing function of the distance from `x` to the pins. So the generators, of
norm `C L`, change by `C η / L`, and the curvature changes by `C η`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex LaughlinSurface

noncomputable section

namespace LaughlinBerry

namespace PinShift

/-! ### Two Hamiltonians with a gap -/

section Gap

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {S : Submodule ℂ F} {H P H' P' : F →L[ℂ] F} {e δ : ℝ}

/-- The part of a ground vector of `H'` outside the ground space of `H`. -/
theorem norm_off_le (hδ : 0 < δ) (h : Gapped S H P e δ) (h' : Gapped S H' P' e δ) (ψ : F) :
    ‖P' ψ - P (P' ψ)‖ ≤ ‖H' - H‖ / δ * ‖ψ‖ := by
  set φ := P' ψ with hφ
  set χ := φ - P φ with hχ
  have h1 : P χ = 0 := by rw [hχ, map_sub, Transport.proj_proj h.proj, sub_self]
  have h2 : H (P φ) = (e : ℂ) • P φ := congrArg (fun T : F →L[ℂ] F => T φ) h.eig
  have h3 : H' φ = (e : ℂ) • φ := congrArg (fun T : F →L[ℂ] F => T ψ) h'.eig
  have h4 : H χ = (e : ℂ) • χ - (H' - H) φ := by
    rw [hχ, map_sub, h2, sub_apply, h3, smul_sub]
    abel
  have h5 := h.gap χ (S.sub_mem (h'.sub ψ) (h.sub φ)) h1
  have h6 : (⟪χ, (e : ℂ) • χ⟫_ℂ).re = e * ‖χ‖ ^ 2 := by
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
    change ((e : ℂ) * ((‖χ‖ : ℝ) : ℂ) ^ 2).re = _
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h7 : -(⟪χ, (H' - H) φ⟫_ℂ).re ≤ ‖χ‖ * (‖H' - H‖ * ‖φ‖) :=
    ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((H' - H).le_opNorm φ) (norm_nonneg _)))
  rw [h4, inner_sub_right, Complex.sub_re, h6] at h5
  have h8 : ‖φ‖ ≤ ‖ψ‖ := (P'.le_opNorm ψ).trans (mul_le_of_le_one_left (norm_nonneg _) h'.proj.norm_le)
  have h9 : ‖χ‖ * (δ * ‖χ‖) ≤ ‖χ‖ * (‖H' - H‖ * ‖ψ‖) := by
    have h10 : ‖χ‖ * (‖H' - H‖ * ‖φ‖) ≤ ‖χ‖ * (‖H' - H‖ * ‖ψ‖) := by gcongr
    nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ, mul_comm]
  rcases (norm_nonneg χ).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; positivity
  · exact le_of_mul_le_mul_left h9 h0

/-- **The ground projections of two Hamiltonians with a gap.** -/
theorem norm_proj_sub_le (hδ : 0 < δ) (h : Gapped S H P e δ) (h' : Gapped S H' P' e δ) :
    ‖P' - P‖ ≤ 2 / δ * ‖H' - H‖ := by
  have h1 : ‖P' - P * P'‖ ≤ ‖H' - H‖ / δ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ => norm_off_le hδ h h' ψ
  have h2 : ‖P - P' * P‖ ≤ ‖H' - H‖ / δ := by
    rw [norm_sub_rev H' H]
    exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ => norm_off_le hδ h' h ψ
  have h3 : ‖P - P * P'‖ ≤ ‖H' - H‖ / δ := by
    have h4 : star (P - P' * P) = P - P * P' := by
      rw [star_sub, star_mul, h.proj.isSelfAdjoint.star_eq, h'.proj.isSelfAdjoint.star_eq]
    rw [← h4, norm_star]
    exact h2
  have h5 : P' - P = (P' - P * P') - (P - P * P') := by abel
  rw [h5]
  refine (norm_sub_le_of_le h1 h3).trans_eq ?_
  ring

end Gap

/-! ### Time averages for two Hamiltonians -/

/-- **The change of a time average.** The Hamiltonian changes by operators `v j` that are local at the cells
`c j`. -/
theorem exists_avg_diff (κ : ℝ) (C C' Mw : ℕ → ℝ) : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (F : Type)
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (N : Net κ F)
    (h : N.Λ → F →L[ℂ] F) (H₁ : F →L[ℂ] F) (w : ℝ → ℂ) (J : Type) [Fintype J] (c : J → N.Λ)
    (v : J → F →L[ℂ] F) (x : N.Λ) (b η : ℝ) (T : F →L[ℂ] F), Moments Mw w →
    (∀ y, IsSelfAdjoint (h y)) → (∀ y, N.Local C y 1 (h y)) → IsSelfAdjoint H₁ →
    H₁ = ∑ y, h y + ∑ j, v j → (∀ j, N.Local C (c j) η (v j)) → 0 ≤ b → 0 ≤ η → N.Local C' x b T →
      ‖timeAvg w H₁ T - timeAvg w (∑ y, h y) T‖ ≤
        C₁ * (η * b) * ∑ j, 1 / (1 + N.d (c j) x) ^ 4 := by
  obtain ⟨C₂, q, hev⟩ := Net.Local.evolve κ C C'
  set G := Net.commConst C C₂ 4 with hG
  set Q := q 2 + q (4 + 2) with hQ
  have hG0 : 0 ≤ G := Net.commConst_nonneg C C₂ _
  refine ⟨G * |TimeFilter.moment Mw (Q + 1)|, by positivity, ?_⟩
  intro F _ _ _ N h H₁ w J _ c v x b η T hw hsa hloc hH₁ hsum hv hb hη hT
  have hM : TimeFilter.HasMoments Mw w := hw.2
  have hH : IsSelfAdjoint (∑ y, h y) := isSelfAdjoint_sum _ fun y _ => hsa y
  set H := ∑ y, h y with hHdef
  set s := ∑ j, 1 / (1 + N.d (c j) x) ^ 4 with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun j _ => by
    have := N.d_nonneg (c j) x
    positivity
  have hcomm : ∀ u : ℝ, ‖(H₁ - H) * evolve H T u - evolve H T u * (H₁ - H)‖ ≤
      G * (η * b) * s * (1 + |u|) ^ Q := by
    intro u
    have hu : 1 ≤ 1 + |u| := by have := abs_nonneg u; linarith
    have hE := hev F N h x b T u hsa hloc hb hT
    rw [← hHdef] at hE
    have h0 : H₁ - H = ∑ j, v j := by rw [hsum, add_sub_cancel_left]
    rw [h0, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ j, G * (1 + |u|) ^ Q * (η * b) * (1 / (1 + N.d (c j) x) ^ 4) := by
          refine norm_sum_le_of_le _ fun j _ => ?_
          have hd := N.d_nonneg (c j) x
          have h1 := Net.Local.norm_comm_le hη hb (hv j) hE 4
          have h2 := TimeFilter.commConst_growth C C₂ q hu 4
          refine h1.trans ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq ?_)
          ring
      _ = _ := by rw [← Finset.mul_sum]; ring
  have hdiff : ∀ t : ℝ, ‖evolve H₁ T t - evolve H T t‖ ≤ G * (η * b) * s * (1 + |t|) ^ (Q + 1) := by
    intro t
    have ht0 := abs_nonneg t
    have h1 : ∀ u : ℝ, |u| ≤ |t| → ‖(H₁ - H) * evolve H T u - evolve H T u * (H₁ - H)‖ ≤
        G * (η * b) * s * (1 + |t|) ^ Q := fun u hu => by
      have hu0 := abs_nonneg u
      have h2 : (1 + |u|) ^ Q ≤ (1 + |t|) ^ Q := pow_le_pow_left₀ (by linarith) (by linarith) Q
      exact (hcomm u).trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    refine (TimeFilter.norm_evolve_sub_le hH₁ T h1).trans ?_
    calc G * (η * b) * s * (1 + |t|) ^ Q * |t| ≤ G * (η * b) * s * (1 + |t|) ^ Q * (1 + |t|) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by rw [pow_succ]; ring
  have hw' := Spectral.moments_integrable hw
  rw [timeAvg, timeAvg, ← integral_sub (TimeFilter.integrable_evolve hH₁ T hw')
    (TimeFilter.integrable_evolve hH T hw')]
  simp only [← smul_sub]
  refine (TimeFilter.norm_integral_le hM hw.1 (by positivity) (Q + 1) hdiff).trans ?_
  refine (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans_eq ?_
  ring

/-! ### The generators of the flux -/

section Ham

variable {R : RefSurface} {A : ℝ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {M : MagLine R A} {W : FockRep M.Space F} {κ : ℝ} {N : SurfNet M W κ} {k n : ℕ}
  {b : Fin n → closedForms R.X} {δ : ℝ} {C : ℕ → ℝ}

/-- The generator of the transport in the direction `t` of the flux. -/
def gen (H : LocalHam N k b δ C) (v : ℝ → ℂ) (a : closedForms R.X) (z : Fin k → R.X) (t : Fin n → ℝ) :
    F →L[ℂ] F := timeAvg v (∑ x, H.h a z x) (∑ x, H.dh a z x t)

theorem gen_eq_sum (H : LocalHam N k b δ C) {v : ℝ → ℂ} (hv : Integrable v) (a : closedForms R.X)
    (z : Fin k → R.X) (t : Fin n → ℝ) :
    gen H v a z t = ∑ x, timeAvg v (∑ y, H.h a z y) (H.dh a z x t) :=
  map_sum (Generators.avg v _ (Generators.sum_sa H a z) hv) _ _

/-- The generator is an operator of norm `C L`. -/
theorem norm_gen_le (H : LocalHam N k b δ C) {v : ℝ → ℂ} (hv : Integrable v) (a : closedForms R.X)
    (z : Fin k → R.X) {t : Fin n → ℝ} (ht : ∀ i, |t i| ≤ 1) :
    ‖gen H v a z t‖ ≤ (∫ s, ‖v s‖) * κ * Net.approxConst C 0 * M.L := by
  have hL := M.L_pos
  have hB := Net.approxConst_nonneg C 0
  have h0 : 0 ≤ ∫ s, ‖v s‖ := integral_nonneg fun _ => norm_nonneg _
  refine (Generators.norm_timeAvg_le (Generators.sum_sa H a z) hv _).trans ?_
  have h1 := FluxCurv.norm_cells_le N (T := fun x => H.dh a z x t)
    (fun x => (H.dh_loc a z x t ht).norm_le' (by positivity)) (by positivity)
  refine (mul_le_mul_of_nonneg_left h1 h0).trans_eq ?_
  field_simp

/-- **The curvature** is the compression of the commutator of two generators. -/
theorem chernAt_eq (F2 : DbarL2Estimate) (hδ : 0 < δ) (H : LocalHam N k b δ C) {Mw : ℕ → ℝ} {v : ℝ → ℂ}
    (hv : Moments Mw v) (hvr : ∀ t, (v t).im = 0) (hv0 : ∫ t, v t = 0)
    (hv1 : ∀ σ : ℝ, δ ≤ |σ| → ∫ t, v t * exp (I * t * σ) = I / σ) (a : closedForms R.X)
    (z : Fin k → R.X) (Nel : ℕ) (i j : Fin n) :
    M.chernAt W Nel a (divisor z) (b i) (b j) = (I / (2 * Real.pi)) •
      (M.P W a (divisor z) Nel * (gen H v a z (Pi.single i 1) * gen H v a z (Pi.single j 1) -
        gen H v a z (Pi.single j 1) * gen H v a z (Pi.single i 1)) * M.P W a (divisor z) Nel) := by
  let ℓ : ℝ × ℝ →L[ℝ] Fin n → ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Pi.single i 1) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Pi.single j 1)
  have hℓ : ∀ p : ℝ × ℝ, ℓ p = p.1 • Pi.single i 1 + p.2 • Pi.single j 1 := fun p => by simp [ℓ]
  have hfun : (fun p : ℝ × ℝ => M.P W (a + p.1 • b i + p.2 • b j) (divisor z) Nel) =
      (fun t : Fin n → ℝ => M.P W (a + ∑ i, t i • b i) (divisor z) Nel) ∘ ℓ := by
    funext p
    have h1 : ∑ m, (ℓ p) m • b m = p.1 • b i + p.2 • b j := by
      change FluxCurv.form b (ℓ p) = _
      rw [hℓ, FluxCurv.add_form, FluxCurv.smul_form, FluxCurv.smul_form, FluxCurv.form_single,
        FluxCurv.form_single]
    simp only [Function.comp_apply]
    rw [h1, add_assoc]
  have h2 := ((P_contDiff F2 R A κ k n b hδ H a z Nel).differentiable (by simp) 0).hasFDerivAt
  have h3 : ℓ 0 = 0 := map_zero _
  rw [← h3] at h2
  have h4 := h2.comp (0 : ℝ × ℝ) ℓ.hasFDerivAt
  have h5 : ℓ (1, 0) = Pi.single i 1 := by rw [hℓ]; simp
  have h6 : ℓ (0, 1) = Pi.single j 1 := by rw [hℓ]; simp
  have hK := Generators.fderiv_P F2 hδ H hv hvr hv0 hv1 a z Nel
  have hP : ∀ t, M.P W a (divisor z) Nel * gen H v a z t * M.P W a (divisor z) Nel = 0 := fun t =>
    (timeAvg_odd (H.gapped a z Nel) hδ
      (Generators.keeps_sum Finset.univ fun x => Generators.dh_neutral H a z x t Nel) hv hv0 hv1).1
  have h7 : M.P W (a + (0 : ℝ × ℝ).1 • b i + (0 : ℝ × ℝ).2 • b j) (divisor z) Nel =
      M.P W a (divisor z) Nel := by simp
  rw [LineData.chernAt, LaughlinBerry.chern, curvature, hfun, h4.fderiv, h7]
  simp only [ContinuousLinearMap.comp_apply, h5, h6, h3]
  congr 1
  exact curvature_eq (FluxCurv.P_proj M.toLineData W a (divisor z) Nel) (hP _) (hP _) (hK _) (hK _)

/-- **The commutator of two generators is bounded**, uniformly in `L`: only the terms at a bounded distance
contribute. -/
theorem exists_comm_bound (κ : ℝ) (C Mw : ℕ → ℝ) : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (R : RefSurface) (A : ℝ)
    (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (M : MagLine R A)
    (W : FockRep M.Space F) (N : SurfNet M W κ) (k n : ℕ) (b : Fin n → closedForms R.X) (δ : ℝ)
    (H : LocalHam N k b δ C) (v : ℝ → ℂ) (a : closedForms R.X) (z : Fin k → R.X) (t t' : Fin n → ℝ),
    Moments Mw v → (∀ i, |t i| ≤ 1) → (∀ i, |t' i| ≤ 1) →
      ‖gen H v a z t * gen H v a z t' - gen H v a z t' * gen H v a z t‖ ≤ C₁ := by
  obtain ⟨E, hE⟩ := Net.Local.filter κ C C Mw
  obtain ⟨C₂, h0, H₂⟩ := FluxCurv.exists_dens κ E E 0
  refine ⟨|κ| * (2 * C₂ 2), by have := h0 2; positivity, ?_⟩
  intro R A F _ _ _ M W N k n b δ H v a z t t' hv ht ht'
  have hL := M.L_pos
  have hC := h0 2
  have hvi := Spectral.moments_integrable hv
  let K : (Fin n → ℝ) → N.Λ → F →L[ℂ] F := fun t x => timeAvg v (∑ y, H.h a z y) (H.dh a z x t)
  have hK : ∀ t, (∀ i, |t i| ≤ 1) → ∀ x, N.Local E x (1 / M.L) (K t x) := fun t ht x =>
    hE F N.toNet (H.h a z) v x (1 / M.L) _ hv.2 hv.1 (H.sa a z) (H.loc a z) (by positivity)
      (H.dh_loc a z x t ht)
  have h1 : gen H v a z t * gen H v a z t' - gen H v a z t' * gen H v a z t =
      ∑ x, ∑ y, (K t x * K t' y - K t' y * K t x) := by
    rw [gen_eq_sum H hvi, gen_eq_sum H hvi, Finset.sum_mul_sum, Finset.sum_mul_sum]
    simp only [Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_comm
  have h2 : ∀ x, ‖∑ y, (K t x * K t' y - K t' y * K t x)‖ ≤ 2 * C₂ 2 * (1 / M.L * (1 / M.L)) := fun x =>
    (H₂ F N.toNet x (1 / M.L) (1 / M.L) (K t x) (K t') (by positivity) (by positivity) (hK t ht x)
      fun y => by rw [pow_zero, mul_one]; exact hK t' ht' y).norm_le (by positivity)
  rw [h1]
  refine (FluxCurv.norm_cells_le N h2 (by positivity)).trans ?_
  calc κ * M.L ^ 2 * (2 * C₂ 2 * (1 / M.L * (1 / M.L))) = κ * (2 * C₂ 2) := by field_simp
    _ ≤ |κ| * (2 * C₂ 2) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)

/-- **The generators at displaced pins** differ by `C η / L`. -/
theorem exists_gen_diff (κ : ℝ) (k : ℕ) (C Mw : ℕ → ℝ) : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (R : RefSurface) (A : ℝ)
    (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (M : MagLine R A)
    (W : FockRep M.Space F) (N : SurfNet M W κ) (n : ℕ) (b : Fin n → closedForms R.X) (δ : ℝ)
    (H : LocalHam N k b δ C) (v : ℝ → ℂ) (a : closedForms R.X) (z z' : Fin k → R.X) (η : ℝ)
    (t : Fin n → ℝ), Moments Mw v → 0 ≤ η → η * C 0 ≤ 1 → (∀ j, M.dist.r (z j) (z' j) ≤ η) →
    (∀ i, |t i| ≤ 1) → ‖gen H v a z' t - gen H v a z t‖ ≤ (C₁ + (∫ s, ‖v s‖) * C₁) * (η / M.L) := by
  obtain ⟨C₂, hC₂, H₂⟩ := exists_avg_diff κ C C Mw
  obtain ⟨S₀, hS₀⟩ := Net.sum_le κ
  set B := Net.approxConst C 0 with hB
  have hB0 : 0 ≤ B := Net.approxConst_nonneg C 0
  refine ⟨C₂ * (k * |S₀|) + k * B, by positivity, ?_⟩
  intro R A F _ _ _ M W N n b δ H v a z z' η t hv hη hηC hz ht
  have hL := M.L_pos
  have hvi := Spectral.moments_integrable hv
  have hI : 0 ≤ ∫ s, ‖v s‖ := integral_nonneg fun _ => norm_nonneg _
  obtain ⟨u, u', hu, hu', hul, hul'⟩ := H.shift a z z' η hη hηC hz
  have hsa := Generators.sum_sa H a z'
  have h1 : gen H v a z' t = timeAvg v (∑ x, H.h a z' x) (∑ x, H.dh a z x t) +
      timeAvg v (∑ x, H.h a z' x) (∑ j, u' j t) := by
    rw [gen, hu' t, Generators.timeAvg_add hsa hvi]
  have h2 : timeAvg v (∑ x, H.h a z' x) (∑ x, H.dh a z x t) =
      ∑ x, timeAvg v (∑ y, H.h a z' y) (H.dh a z x t) :=
    map_sum (Generators.avg v _ hsa hvi) _ _
  have h3 : gen H v a z' t - gen H v a z t =
      ∑ x, (timeAvg v (∑ y, H.h a z' y) (H.dh a z x t) - timeAvg v (∑ y, H.h a z y) (H.dh a z x t)) +
        timeAvg v (∑ x, H.h a z' x) (∑ j, u' j t) := by
    rw [h1, h2, gen_eq_sum H hvi, Finset.sum_sub_distrib]
    abel
  -- the change of the Hamiltonian
  have h4 : ‖∑ x, (timeAvg v (∑ y, H.h a z' y) (H.dh a z x t) -
      timeAvg v (∑ y, H.h a z y) (H.dh a z x t))‖ ≤ C₂ * (k * |S₀|) * (η / M.L) := by
    calc _ ≤ ∑ x, C₂ * (η * (1 / M.L)) * ∑ j, 1 / (1 + N.d (N.cell (z j)) x) ^ 4 :=
          norm_sum_le_of_le _ fun x _ => H₂ F N.toNet (H.h a z) _ v (Fin k) (fun j => N.cell (z j)) u x
            (1 / M.L) η _ hv (H.sa a z) (H.loc a z) hsa hu (fun j => (hul j).2) (by positivity) hη
            (H.dh_loc a z x t ht)
      _ = C₂ * (η * (1 / M.L)) * ∑ j, ∑ x, 1 / (1 + N.d (N.cell (z j)) x) ^ 4 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ C₂ * (η * (1 / M.L)) * ∑ _j : Fin k, |S₀| :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
            (hS₀ F N.toNet _).trans (le_abs_self _)) (by positivity)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  -- the change of the derivative
  have h5 : ‖timeAvg v (∑ x, H.h a z' x) (∑ j, u' j t)‖ ≤ (∫ s, ‖v s‖) * (k * B * (η / M.L)) := by
    refine (Generators.norm_timeAvg_le hsa hvi _).trans (mul_le_mul_of_nonneg_left ?_ hI)
    refine (norm_sum_le_of_le _ fun j _ => (hul' j t ht).norm_le' (by positivity)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h6 : 0 ≤ k * B * (η / M.L) := by positivity
  have h7 : 0 ≤ (∫ s, ‖v s‖) * (C₂ * (k * |S₀|) * (η / M.L)) := by positivity
  rw [h3]
  refine (norm_add_le_of_le h4 h5).trans ?_
  linarith

/-- The change of the sum of the terms of the Hamiltonian. -/
theorem norm_ham_sub_le (H : LocalHam N k b δ C) (a : closedForms R.X) {z z' : Fin k → R.X} {η : ℝ}
    (hη : 0 ≤ η) (hηC : η * C 0 ≤ 1) (hz : ∀ j, M.dist.r (z j) (z' j) ≤ η) :
    ‖∑ x, H.h a z' x - ∑ x, H.h a z x‖ ≤ k * Net.approxConst C 0 * η := by
  obtain ⟨u, u', hu, -, hul, -⟩ := H.shift a z z' η hη hηC hz
  rw [hu, add_sub_cancel_left]
  refine (norm_sum_le_of_le _ fun j _ => (hul j).2.norm_le' hη).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end Ham

/-! ### Compressed commutators -/

/-- The change of a compressed commutator. -/
theorem norm_compress_sub_le {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {P P' K₁ K₂ K₁' K₂' : F →L[ℂ] F} (hP : ‖P‖ ≤ 1) (hP' : ‖P'‖ ≤ 1) {p g d c : ℝ} (hp : ‖P' - P‖ ≤ p)
    (h₁ : ‖K₁‖ ≤ g) (h₂ : ‖K₂‖ ≤ g) (h₁' : ‖K₁'‖ ≤ g) (h₂' : ‖K₂'‖ ≤ g) (hd₁ : ‖K₁' - K₁‖ ≤ d)
    (hd₂ : ‖K₂' - K₂‖ ≤ d) (hc : ‖K₁ * K₂ - K₂ * K₁‖ ≤ c) :
    ‖P' * (K₁' * K₂' - K₂' * K₁') * P' - P * (K₁ * K₂ - K₂ * K₁) * P‖ ≤ 4 * (g * d) + 2 * (p * c) := by
  have h1 : (K₁' * K₂' - K₂' * K₁') - (K₁ * K₂ - K₂ * K₁) = ((K₁' - K₁) * K₂' + K₁ * (K₂' - K₂)) -
      ((K₂' - K₂) * K₁' + K₂ * (K₁' - K₁)) := by noncomm_ring
  have h2 : ‖(K₁' * K₂' - K₂' * K₁') - (K₁ * K₂ - K₂ * K₁)‖ ≤ 4 * (g * d) := by
    rw [h1]
    refine (norm_sub_le_of_le (norm_add_le_of_le (norm_mul_le_of_le hd₁ h₂') (norm_mul_le_of_le h₁ hd₂))
      (norm_add_le_of_le (norm_mul_le_of_le hd₂ h₁') (norm_mul_le_of_le h₂ hd₁))).trans_eq ?_
    ring
  set X := K₁ * K₂ - K₂ * K₁
  set X' := K₁' * K₂' - K₂' * K₁'
  have h3 : P' * X' * P' - P * X * P = P' * (X' - X) * P' + ((P' - P) * X * P' + P * X * (P' - P)) := by
    noncomm_ring
  rw [h3]
  refine (norm_add_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le hP' h2) hP')
    (norm_add_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le hp hc) hP')
      (norm_mul_le_of_le (norm_mul_le_of_le hP hc) hp))).trans_eq ?_
  ring

end PinShift

/-- **Small displacements of the pins**, with a bound that is linear in the displacement. -/
theorem pin_shift_linear (F2 : DbarL2Estimate) (R : RefSurface) (A : ℝ) (k : ℕ) (b b' : closedForms R.X) :
    ∃ C L₀ : ℝ, 0 < C ∧ ∀ M : MagLine R A, L₀ ≤ M.L → ∀ (N : ℕ) (F : Type) [NormedAddCommGroup F]
      [InnerProductSpace ℂ F] [CompleteSpace F] (W : FockRep M.Space F) (a : closedForms R.X)
      (z z' : Fin k → R.X) (η : ℝ), 0 ≤ η → η * C ≤ 1 → (∀ j, M.dist.r (z j) (z' j) ≤ η) →
        ‖M.P W a (divisor z') N - M.P W a (divisor z) N‖ ≤ C * η ∧
        ‖M.chernAt W N a (divisor z') b b' - M.chernAt W N a (divisor z) b b'‖ ≤ C * η := by
  obtain ⟨κ, hκ, Hnet⟩ := exists_surfNet A
  obtain ⟨δ, L₀, C₀, hδ, hL₀, Hham⟩ := exists_localHam F2 R A κ k 2 ![b, b']
  obtain ⟨Mw, w, v, -, -, hv, -, -, hvr, -, -, hv0, hv1, -, -⟩ := exists_weights hδ
  obtain ⟨C₁, hC₁, H₁⟩ := PinShift.exists_comm_bound κ C₀ Mw
  obtain ⟨C₂, hC₂, H₂⟩ := PinShift.exists_gen_diff κ k C₀ Mw
  have hvi := Spectral.moments_integrable hv
  set J := ∫ s, ‖v s‖ with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun _ => norm_nonneg _
  set B := Net.approxConst C₀ 0 with hB
  have hB0 : 0 ≤ B := Net.approxConst_nonneg C₀ 0
  set p := 2 / δ * (k * B) with hp
  have hp0 : 0 ≤ p := by positivity
  set q := 4 * (J * κ * B * (C₂ + J * C₂)) + 2 * (p * C₁) with hq
  have hq0 : 0 ≤ q := by positivity
  refine ⟨1 + |C₀ 0| + p + q, L₀, by positivity, ?_⟩
  intro M hM Nel F _ _ _ W a z z' η hη hηC hz
  have hL := M.L_pos
  obtain ⟨N⟩ := Hnet R M (hL₀.trans hM) F W
  obtain ⟨H⟩ := Hham M hM F W N
  have hη0 : η * C₀ 0 ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left ?_ hη).trans hηC
    linarith [le_abs_self (C₀ 0)]
  have hP : ‖M.P W a (divisor z') Nel - M.P W a (divisor z) Nel‖ ≤ p * η := by
    refine (PinShift.norm_proj_sub_le hδ (H.gapped a z Nel) (H.gapped a z' Nel)).trans ?_
    refine (mul_le_mul_of_nonneg_left (PinShift.norm_ham_sub_le H a hη hη0 hz)
      (by positivity)).trans_eq ?_
    ring
  refine ⟨hP.trans (mul_le_mul_of_nonneg_right ?_ hη), ?_⟩
  · linarith [abs_nonneg (C₀ 0)]
  have hch : ∀ z : Fin k → R.X, M.chernAt W Nel a (divisor z) b b' = _ := fun z =>
    PinShift.chernAt_eq F2 hδ H hv hvr hv0 hv1 a z Nel 0 1
  have hg := fun (z : Fin k → R.X) (i : Fin 2) =>
    PinShift.norm_gen_le H hvi a z (FluxCurv.single_le i)
  have hd := fun i : Fin 2 => H₂ R A F M W N 2 _ δ H v a z z' η _ hv hη hη0 hz (FluxCurv.single_le i)
  have hc := H₁ R A F M W N k 2 _ δ H v a z _ _ hv (FluxCurv.single_le 0) (FluxCurv.single_le 1)
  have key := PinShift.norm_compress_sub_le
    (FluxCurv.P_proj M.toLineData W a (divisor z) Nel).norm_le
    (FluxCurv.P_proj M.toLineData W a (divisor z') Nel).norm_le hP (hg z 0) (hg z 1) (hg z' 0) (hg z' 1)
    (hd 0) (hd 1) hc
  rw [hch z', hch z, ← smul_sub, norm_smul]
  calc _ ≤ 1 * (4 * (J * κ * B * M.L * ((C₂ + J * C₂) * (η / M.L))) + 2 * (p * η * C₁)) :=
        mul_le_mul FluxCurv.norm_factor key (norm_nonneg _) zero_le_one
    _ = q * η := by rw [hq]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (C₀ 0)]) hη

/-- **Small displacements of the pins.** -/
theorem pin_shift (F2 : DbarL2Estimate) (R : RefSurface) (A : ℝ) (k : ℕ) (b b' : closedForms R.X) :
    ∃ C L₀ : ℝ, 0 < C ∧ ∀ M : MagLine R A, L₀ ≤ M.L → ∀ (N : ℕ) (F : Type) [NormedAddCommGroup F]
      [InnerProductSpace ℂ F] [CompleteSpace F] (W : FockRep M.Space F) (a : closedForms R.X)
      (z z' : Fin k → R.X) (η : ℝ), 0 ≤ η → η * C ≤ 1 → (∀ j, M.dist.r (z j) (z' j) ≤ η) →
        ‖M.P W a (divisor z') N - M.P W a (divisor z) N‖ ≤ C * √η ∧
        ‖M.chernAt W N a (divisor z') b b' - M.chernAt W N a (divisor z) b b'‖ ≤ C * √η := by
  obtain ⟨C, L₀, hC, H⟩ := pin_shift_linear F2 R A k b b'
  refine ⟨1 + C, L₀, by positivity, ?_⟩
  intro M hM N F _ _ _ W a z z' η hη hηC hz
  have h1 : 0 ≤ η * C := by positivity
  obtain ⟨h2, h3⟩ := H M hM N F W a z z' η hη (by linarith) hz
  have h4 : η ≤ √η := Real.le_sqrt_of_sq_le (by nlinarith)
  have h5 : C * η ≤ (1 + C) * √η := by
    have := Real.sqrt_nonneg η
    nlinarith
  exact ⟨h2.trans h5, h3.trans h5⟩

end LaughlinBerry
