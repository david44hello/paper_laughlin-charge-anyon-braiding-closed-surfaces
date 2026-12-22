-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.System
public import LaughlinSurface.Compare
public import LaughlinSurface.JetLimit
public import LaughlinSurface.GeomDist

@[expose] public section

/-!
# The inner products of the jets of the system, seen in one physical frame

The jets of the jet system come from finitely many frames. In the disc of any physical frame `P` their
inner products are close to the planar ones, up to the phases of the changes from `P` to the chosen
frames.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace Laplacian
open MeasureTheory Set Complex

noncomputable section

namespace LaughlinSurface

namespace KerLimit

section Hilbert

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The norm of a vector is bounded by the norm of the functional that it represents. -/
lemma norm_le_of_inner {p : H} {B : ℝ} (hB : 0 ≤ B) (hp : ∀ s, ‖⟪p, s⟫_ℂ‖ ≤ B * ‖s‖) : ‖p‖ ≤ B := by
  rcases (norm_nonneg p).eq_or_lt with h0 | h0
  · rw [← h0]; exact hB
  · have h1 := hp p
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h1
    exact le_of_mul_le_mul_right (by linarith [sq ‖p‖]) h0

/-- Two pairs of vectors that are close up to phases have close inner products up to phases. -/
lemma inner_close {u₀ u₁ p₀ p₁ : H} {α β q : ℂ} {B e e' : ℝ} (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1)
    (he : 0 ≤ e) (h₀ : ‖conj α • u₀ - p₀‖ ≤ e) (h₁ : ‖conj β • u₁ - p₁‖ ≤ e)
    (hB₀ : ‖p₀‖ ≤ B) (hB₁ : ‖p₁‖ ≤ B) (hq : ‖⟪p₀, p₁⟫_ℂ - q‖ ≤ e') :
    ‖⟪u₀, u₁⟫_ℂ - conj α * β * q‖ ≤ e * (2 * B + e) + e' := by
  have hα' : conj α * α = 1 := by rw [conj_mul', hα]; norm_num
  have hβ' : conj β * β = 1 := by rw [conj_mul', hβ]; norm_num
  have h1 : ⟪u₀, u₁⟫_ℂ - conj α * β * q =
      conj α * β * (⟪conj α • u₀, conj β • u₁⟫_ℂ - q) := by
    rw [inner_smul_left, inner_smul_right, conj_conj]
    linear_combination (-(conj β * β) * ⟪u₀, u₁⟫_ℂ) * hα' - ⟪u₀, u₁⟫_ℂ * hβ'
  have h2 : ⟪conj α • u₀, conj β • u₁⟫_ℂ - q = ⟪conj α • u₀ - p₀, conj β • u₁⟫_ℂ +
      ⟪p₀, conj β • u₁ - p₁⟫_ℂ + (⟪p₀, p₁⟫_ℂ - q) := by
    rw [inner_sub_left, inner_sub_right]; ring
  have h3 : ‖conj β • u₁‖ ≤ B + e := by
    have := norm_add_le p₁ (conj β • u₁ - p₁)
    rw [add_sub_cancel] at this
    linarith
  have hB : 0 ≤ B := (norm_nonneg _).trans hB₀
  have h4 : ‖⟪conj α • u₀ - p₀, conj β • u₁⟫_ℂ‖ ≤ e * (B + e) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul h₀ h3 (norm_nonneg _) he)
  have h5 : ‖⟪p₀, conj β • u₁ - p₁⟫_ℂ‖ ≤ B * e :=
    (norm_inner_le_norm _ _).trans (mul_le_mul hB₀ h₁ (norm_nonneg _) hB)
  rw [h1, norm_mul, norm_mul, norm_conj, hα, hβ, one_mul, one_mul, h2]
  have h6 := norm_add₃_le (a := ⟪conj α • u₀ - p₀, conj β • u₁⟫_ℂ)
    (b := ⟪p₀, conj β • u₁ - p₁⟫_ℂ) (c := ⟪p₀, p₁⟫_ℂ - q)
  linarith

end Hilbert

section Line

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {E : HolLine X}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] in
lemma hol_val (s : HolLine.HolSpace E) : E.IsHol s.val :=
  Subtype.property (p := (· ∈ E.holSections)) s

/-- A linear functional on holomorphic sections is represented by a vector. -/
lemma exists_vec (e : H ≃ₗ[ℂ] HolLine.HolSpace E) (ℓ : (E.ι → X → ℂ) → ℂ)
    (hadd : ∀ s t, E.IsHol s → E.IsHol t → ℓ (s + t) = ℓ s + ℓ t)
    (hsmul : ∀ (a : ℂ) s, E.IsHol s → ℓ (a • s) = a * ℓ s) :
    ∃ p : H, ∀ s, ⟪p, s⟫_ℂ = ℓ (e s).val := by
  have : CompleteSpace H := FiniteDimensional.complete ℂ H
  let f : H →ₗ[ℂ] ℂ :=
    { toFun := fun s => ℓ (e s).val
      map_add' := fun s t => by
        rw [map_add]; exact hadd _ _ (hol_val (e s)) (hol_val (e t))
      map_smul' := fun a s => by
        rw [map_smul]; exact hsmul _ _ (hol_val (e s)) }
  exact ⟨(InnerProductSpace.toDual ℂ H).symm (LinearMap.toContinuousLinearMap f), fun s =>
    InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (x := s) (y := LinearMap.toContinuousLinearMap f)⟩

omit [FiniteDimensional ℂ H] in
/-- The section of a vector that represents a functional is a representing section. -/
lemma isRepr_of_vec [MeasurableSpace X] {w : E.HermWeight} {ν : Measure X}
    (e : H ≃ₗ[ℂ] HolLine.HolSpace E)
    (hin : ∀ s t, ⟪s, t⟫_ℂ = ∫ x, w.ip (e s).val (e t).val x ∂ν)
    {ℓ : (E.ι → X → ℂ) → ℂ} {p : H} (hp : ∀ s, ⟪p, s⟫_ℂ = ℓ (e s).val) :
    HolLine.IsRepr w ν ℓ (e p).val := by
  refine ⟨hol_val (e p), fun t ht => ?_⟩
  obtain ⟨s, hs⟩ := e.surjective (⟨t, ht⟩ : HolLine.HolSpace E)
  have h1 : (e s).val = t := by rw [hs]; rfl
  rw [← h1, ← hin, hp]

/-- **The inner products in one line.** `u₀` and `u₁` represent jets in other frames, `α` and `β` are
the phases of the changes of frame. -/
lemma line_limit [MeasurableSpace X] {w : E.HermWeight} {h : SurfMetric X} {L m R δ : ℝ} {o : X}
    {ν : Measure X} (e : H ≃ₗ[ℂ] HolLine.HolSpace E)
    (hin : ∀ s t, ⟪s, t⟫_ℂ = ∫ x, w.ip (e s).val (e t).val x ∂ν)
    (P : HolLine.PhysFrame w h L m R δ o) {z z' : ℂ} (hz : ‖z‖ < R) (hz' : ‖z'‖ < R) (j : ℕ)
    {u₀ u₁ : H} {α β q : ℂ} {B η e' : ℝ} (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) (hη : 0 ≤ η) (hB : 0 ≤ B)
    (h₀ : ∀ s, ‖P.jet 0 z (e s).val - α * ⟪u₀, s⟫_ℂ‖ ≤ η * ‖s‖)
    (h₁ : ∀ s, ‖P.jet j z' (e s).val - β * ⟪u₁, s⟫_ℂ‖ ≤ η * ‖s‖)
    (hB₀ : ∀ s, ‖P.jet 0 z (e s).val‖ ≤ B * ‖s‖)
    (hB₁ : ∀ s, ‖P.jet j z' (e s).val‖ ≤ B * ‖s‖)
    (hq : ∀ k, HolLine.IsRepr w ν (P.jet 0 z) k → ‖P.jet j z' k - conj q‖ ≤ e') :
    ‖⟪u₀, u₁⟫_ℂ - conj α * β * q‖ ≤ η * (2 * B + η) + e' := by
  obtain ⟨p₀, hp₀⟩ := exists_vec e (P.jet 0 z) (fun s t hs ht => P.jet_add 0 hz hs ht)
    (fun a s hs => P.jet_smul 0 hz a hs)
  obtain ⟨p₁, hp₁⟩ := exists_vec e (P.jet j z') (fun s t hs ht => P.jet_add j hz' hs ht)
    (fun a s hs => P.jet_smul j hz' a hs)
  refine inner_close (p₀ := p₀) (p₁ := p₁) hα hβ hη ?_ ?_ ?_ ?_ ?_
  · refine norm_le_of_inner hη fun s => ?_
    rw [inner_sub_left, inner_smul_left, conj_conj, hp₀, norm_sub_rev]
    exact h₀ s
  · refine norm_le_of_inner hη fun s => ?_
    rw [inner_sub_left, inner_smul_left, conj_conj, hp₁, norm_sub_rev]
    exact h₁ s
  · exact norm_le_of_inner hB fun s => by rw [hp₀]; exact hB₀ s
  · exact norm_le_of_inner hB fun s => by rw [hp₁]; exact hB₁ s
  · have h2 := hq _ (isRepr_of_vec e hin hp₀)
    rw [← hp₁, ← inner_conj_symm, ← map_sub, norm_conj] at h2
    exact h2

end Line

/-- The Cauchy estimate for all jets up to the order `N`, with one constant. -/
lemma jet_le_unif {m : ℝ} (hm : 1 ≤ m) (N : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ j ≤ N,
    ∀ (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] (E : HolLine X) (w : E.HermWeight)
      (h : SurfMetric X) (L R δ : ℝ) (o : X) (P : HolLine.PhysFrame w h L m R δ o), δ ≤ 1 / 2 →
      ∀ z : ℂ, ‖z‖ + 1 < R → ∀ s, E.IsHol s → ∀ M : ℝ, 0 ≤ M →
        (∀ x, w.nsq s x ≤ M ^ 2) → ‖P.jet j z s‖ ≤ C * M := by
  choose C hC0 hC using fun j => HolLine.jet_le hm j
  refine ⟨∑ j ∈ Finset.range (N + 1), C j, Finset.sum_pos (fun j _ => hC0 j) (by simp), ?_⟩
  intro j hj X _ _ E w h L R δ o P hδ z hz s hs M hM hsM
  refine (hC j X E w h L R δ o P hδ z hz s hs M hM fun ζ _ => hsM _).trans ?_
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := C) (fun i _ => (hC0 i).le) (Finset.mem_range.2 (by omega))) hM

/-- The pointwise bound by the norm for one line. -/
lemma nsq_le_line (A : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) : ∃ C : ℝ, 0 < C ∧
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace ℂ X]
      [IsManifold 𝓘(ℂ) ω X] [MeasurableSpace X] [BorelSpace X] (h : SurfMetric X) (μ : Measure X)
      (_ : h.IsArea μ) (_ : BoundedGeom A h μ) (L m : ℝ), 1 ≤ L → 1 ≤ m →
      ∀ (E : HolLine X) (w : E.HermWeight),
      (∀ i, ∀ z ∈ (E.chart i).target, w.curv i z ≤ Λ * L ^ 2 * h.dens (E.chart i) z) →
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (e : H ≃ₗ[ℂ] HolLine.HolSpace E),
      (∀ s t, ⟪s, t⟫_ℂ = ∫ x, w.ip (e s).val (e t).val x
        ∂(ENNReal.ofReal (m * L ^ 2 / (2 * Real.pi)) • μ)) →
      ∀ s x, w.nsq (e s).val x ≤ (C * ‖s‖) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := local_bound_geom A hΛ
  refine ⟨√(C * (2 * Real.pi)), by positivity, ?_⟩
  intro X _ _ _ _ _ _ _ h μ hμ g L m hL hm E w hw H _ _ e hin s x
  have : IsFiniteMeasure μ := h.finite_area hμ
  have h1 := hC X h μ hμ g L hL E w hw (e s).val (e s).hol.1 x
    fun y _ i => by rw [(e s).hol.2]; rfl
  have hI0 : 0 ≤ ∫ y, w.nsq (e s).val y ∂μ := integral_nonneg fun y => w.nsq_nonneg _ y
  have h2 : ∫ y in {y | g.dist L x y < 1}, w.nsq (e s).val y ∂μ ≤ ∫ y, w.nsq (e s).val y ∂μ :=
    setIntegral_le_integral (HolLine.integrable_nsq w μ (e s).hol.1)
      (Filter.Eventually.of_forall fun q => w.nsq_nonneg _ q)
  have h3 : ‖s‖ ^ 2 = m * L ^ 2 / (2 * Real.pi) * ∫ y, w.nsq (e s).val y ∂μ := by
    have h4 : ‖s‖ ^ 2 = (⟪s, s⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) s).symm
    rw [h4, hin s s]
    simp only [w.ip_self]
    rw [integral_complex_ofReal, ofReal_re, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  rw [mul_pow, Real.sq_sqrt (by positivity), h3]
  have h5 : L ^ 2 * ∫ y, w.nsq (e s).val y ∂μ ≤ m * (L ^ 2 * ∫ y, w.nsq (e s).val y ∂μ) :=
    le_mul_of_one_le_left (by positivity) hm
  calc w.nsq (e s).val x ≤ C * (L ^ 2 * ∫ y, w.nsq (e s).val y ∂μ) :=
        h1.trans (by gcongr)
    _ ≤ C * (m * (L ^ 2 * ∫ y, w.nsq (e s).val y ∂μ)) := by gcongr
    _ = _ := by field_simp

/-- The curvature of `𝓛² ⊗ K` is at most a constant times the physical area. -/
lemma sqK_curv_le {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [MeasurableSpace X] {A : ℝ} {h : SurfMetric X} {μ : Measure X} (g : BoundedGeom A h μ) {L : ℝ}
    (hL1 : 1 ≤ L) (hL : 0 < L ^ 2) {E : HolLine X} {w : E.HermWeight}
    (hw : w.CurvIn (h.scale (L ^ 2) hL) (1 - 1 / 2) (1 + 1 / 2)) (i : E.ι) {z : ℂ}
    (hz : z ∈ (E.chart i).target) :
    (w.sqK (h.scale (L ^ 2) hL)).curv i z ≤ (3 + |A|) * L ^ 2 * h.dens (E.chart i) z := by
  have hd := h.pos _ (E.chart_hol i) z hz
  have h1 := (hw i z hz).2
  have h2 := g.gauss _ (E.chart_hol i) z hz
  have h3 : Δ (fun ζ => Real.log ((h.scale (L ^ 2) hL).dens (E.chart i) ζ)) z =
      Δ (fun ζ => Real.log (h.dens (E.chart i) ζ)) z := by
    have hev : (fun ζ => Real.log ((h.scale (L ^ 2) hL).dens (E.chart i) ζ)) =ᶠ[𝓝 z]
        (fun ζ => Real.log (h.dens (E.chart i) ζ)) + fun _ => Real.log (L ^ 2) := by
      filter_upwards [(E.chart i).open_target.mem_nhds hz] with ζ hζ
      simp only [SurfMetric.scale, Pi.add_apply]
      rw [Real.log_mul hL.ne' (h.pos _ (E.chart_hol i) ζ hζ).ne', add_comm]
    have hs : ContDiffAt ℝ 2 (fun ζ => Real.log (h.dens (E.chart i) ζ)) z :=
      ((h.contDiffAt (E.chart_hol i) hz).log hd.ne').of_le (by simp)
    have h0 : Δ (fun _ : ℂ => Real.log (L ^ 2)) z = 0 := by
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
      simp [iteratedFDeriv_two_apply]
    rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds, hs.laplacian_add contDiffAt_const,
      h0, add_zero]
  have hE : z ∈ (E.sqK.chart i).target := hz
  rw [HolLine.sqK_curv w _ i hz, h3]
  simp only [SurfMetric.scale] at h1
  have h4 := (le_abs_self _).trans h2
  have h5 : A * h.dens (E.chart i) z ≤ |A| * L ^ 2 * h.dens (E.chart i) z := by
    have h6 : A ≤ |A| * L ^ 2 :=
      (le_abs_self A).trans (le_mul_of_one_le_right (abs_nonneg A) (one_le_pow₀ hL1))
    exact mul_le_mul_of_nonneg_right h6 hd.le
  have h7 : 0 ≤ |A| * L ^ 2 * h.dens (E.chart i) z := by positivity
  linarith

end KerLimit

/-- A pointwise bound for sections of the two lines by their norms, uniform in all models. -/
theorem nsq_le_norm (A : ℝ) : ∃ C L₀ : ℝ, 0 < C ∧ 1 ≤ L₀ ∧ ∀ S : SurfaceModel A, L₀ ≤ S.L →
    S.Near (1 / 2) →
      (∀ (s : S.U) (x : S.X), S.w.nsq (S.toU s).val x ≤ (C * ‖s‖) ^ 2) ∧
      ∀ (s : S.V) (x : S.X),
        (S.w.sqK (S.h.scale (S.L ^ 2) S.L_pos)).nsq (S.toV s).val x ≤ (C * ‖s‖) ^ 2 := by
  obtain ⟨C₁, hC₁, H₁⟩ := KerLimit.nsq_le_line A (Λ := 3 / 2) (by norm_num)
  obtain ⟨C₂, hC₂, H₂⟩ := KerLimit.nsq_le_line A (Λ := 3 + |A|) (by positivity)
  refine ⟨max C₁ C₂, 1, hC₁.trans_le (le_max_left _ _), le_rfl, fun S hL hS => ⟨fun s x => ?_,
    fun s x => ?_⟩⟩
  · refine (H₁ S.X S.h S.area S.isArea S.geom S.L 1 hL le_rfl S.E S.w (fun i z hz => ?_) S.U S.toU
      (by simpa only [one_mul] using S.innerU) s x).trans ?_
    · have h1 := (hS i z hz).2
      simp only [SurfMetric.scale] at h1
      linarith
    · gcongr
      exact le_max_left _ _
  · refine (H₂ S.X S.h S.area S.isArea S.geom S.L 2 hL one_le_two S.E.sqK _
      (fun i z hz => KerLimit.sqK_curv_le S.geom hL S.L_pos hS i hz) S.V S.toV S.innerV s x).trans ?_
    gcongr
    exact le_max_right _ _

/-- **The inner products of jets in a physical frame.** -/
theorem ker_limit (F2 : DbarL2Estimate) (A : ℝ) (N : ℕ) {R₁ ε : ℝ} (hR₁ : 0 < R₁) (hε : 0 < ε) :
    ∃ R₀ δ₁ L₀ δ₀ : ℝ, R₁ ≤ R₀ ∧ 0 < δ₁ ∧ 1 ≤ L₀ ∧ 0 < δ₀ ∧
      ∀ S : SurfaceModel A, L₀ ≤ S.L → S.Near δ₀ →
      ∀ (R δ : ℝ) (hR : 1 ≤ R) (hδ : δ ≤ 1 / 2), R₀ ≤ R → δ ≤ δ₁ →
      ∀ (D : JetData S R δ) (o : S.X) (P : HolLine.PhysFrame S.w S.h S.L 1 R δ o),
      ∃ gauge rot : ℂ → ℂ, (∀ z, ‖gauge z‖ = 1) ∧ (∀ z, ‖rot z‖ = 1) ∧
        ∀ z z' : ℂ, ‖z‖ < R₁ → ‖z'‖ < R₁ → ∀ j ≤ N,
          ‖⟪D.u hR 0 (P.pt z), D.u hR j (P.pt z')⟫_ℂ -
            conj (gauge z) * gauge z' * rot z' ^ j * LaughlinGap.planarU j z z'‖ ≤ ε ∧
          ‖⟪D.v hR hδ 0 (P.pt z), D.v hR hδ j (P.pt z')⟫_ℂ -
            conj (gauge z ^ 2 * rot z) * gauge z' ^ 2 * rot z' ^ (j + 1) *
              LaughlinGap.planarV j z z'‖ ≤ ε := by
  obtain ⟨C, L₁, hC, hL₁, HC⟩ := nsq_le_norm A
  obtain ⟨B₁, hB₁, HB₁⟩ := KerLimit.jet_le_unif (m := 1) le_rfl N
  obtain ⟨B₂, hB₂, HB₂⟩ := KerLimit.jet_le_unif (m := 2) one_le_two N
  set B : ℝ := max B₁ B₂ * C with hBdef
  have hB : 0 < B := mul_pos (hB₁.trans_le (le_max_left _ _)) hC
  set η : ℝ := min 1 (ε / (2 * (2 * B + 1))) with hηdef
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηε : η * (2 * B + η) + ε / 2 ≤ ε := by
    have h1 : η * (2 * B + 1) ≤ ε / 2 := by
      calc η * (2 * B + 1) ≤ ε / (2 * (2 * B + 1)) * (2 * B + 1) := by
            gcongr; exact min_le_right _ _
        _ = ε / 2 := by field_simp
    have h2 : η * (2 * B + η) ≤ η * (2 * B + 1) := by gcongr
    linarith
  set r : ℝ := max R₁ 1 with hrdef
  have hr : 0 < r := one_pos.trans_le (le_max_right _ _)
  obtain ⟨Rc, δc, hRc, hδc, -, Hc⟩ := HolLine.jet_compare N hr (ε := η / C) (by positivity)
  obtain ⟨LU, δU, RU, hLU, hδU, hRU, HU⟩ :=
    HolLine.jet_local F2 A (m := 1) le_rfl N hR₁ (half_pos hε)
  obtain ⟨LV, δV, RV, hLV, hδV, hRV, HV⟩ :=
    HolLine.jet_local F2 A (m := 2) one_le_two N hR₁ (half_pos hε)
  obtain ⟨Lq, δq, hLq, hδq, Hq⟩ := sqK_curvIn A hδV
  refine ⟨max (max Rc RU) (max RV (r + 2)), min (min δc δU) (min (δV / 4) (1 / 8)),
    max (max L₁ LU) (max LV Lq), min (1 / 2) (min δU δq),
    hRU.trans ((le_max_right _ _).trans (le_max_left _ _)),
    lt_min (lt_min hδc hδU) (lt_min (by positivity) (by norm_num)),
    hL₁.trans ((le_max_left _ _).trans (le_max_left _ _)),
    lt_min (by norm_num) (lt_min hδU hδq), ?_⟩
  intro S hL hS R δ hR hδ hR₀ hδ₁ D o P
  simp only [max_le_iff] at hL hR₀
  simp only [le_min_iff] at hδ₁
  obtain ⟨⟨hL1, hL2⟩, hL3, hL4⟩ := hL
  obtain ⟨⟨hR1, hR2⟩, hR3, hR4⟩ := hR₀
  obtain ⟨⟨hd1, hd2⟩, hd3, hd4⟩ := hδ₁
  have hnear {t : ℝ} (ht : min (1 / 2) (min δU δq) ≤ t) : S.Near t :=
    HolLine.JetLimit.curvIn_mono (by linarith) (by linarith) hS
  have hS1 : S.Near (1 / 2) := hnear (min_le_left _ _)
  have hS2 : S.Near δU := hnear ((min_le_right _ _).trans (min_le_left _ _))
  have hS3 : S.Near δq := hnear ((min_le_right _ _).trans (min_le_right _ _))
  have hSV := Hq S.X S.h S.area S.geom S.L S.L_pos hL4 S.E S.w hS3
  obtain ⟨hCU, hCV⟩ := HC S hL1 hS1
  have hRr : R₁ ≤ r := le_max_left _ _
  -- the phases of the change from `P` to the chosen frame
  have hphase (z : ℂ) : ∃ θ ρ : ℂ, ‖θ‖ = 1 ∧ ‖ρ‖ = 1 ∧ (‖z‖ < R₁ → ∀ j ≤ N,
      (∀ s : S.U, ‖P.jet j z (S.toU s).val - θ * ρ ^ j * ⟪D.u hR j (P.pt z), s⟫_ℂ‖ ≤ η * ‖s‖) ∧
      (∀ s : S.V, ‖(P.sq S.L_pos hδ).jet j z (S.toV s).val -
        θ ^ 2 * ρ ^ (j + 1) * ⟪D.v hR hδ j (P.pt z), s⟫_ℂ‖ ≤ η * ‖s‖)) := by
    by_cases hz : ‖z‖ < R₁
    swap
    · exact ⟨1, 1, norm_one, norm_one, fun h => absurd h hz⟩
    obtain ⟨θ, ρ, hθ, hρ, h1⟩ := Hc S.X S.E S.w S.h S.L R δ o (D.o (D.κ (P.pt z))) S.L_pos hδ hd1 hR1
      P (D.Q (D.κ (P.pt z))) z (D.ζ (P.pt z)) (hz.trans_le hRr)
      ((D.ζ_lt _).trans_le (le_max_right _ _)) (D.pt_eq _).symm
    have hc (t : ℝ) : η / C * (C * t) = η * t := by field_simp
    refine ⟨θ, ρ, hθ, hρ, fun _ j hj => ⟨fun s => ?_, fun s => ?_⟩⟩
    · rw [D.inner_u hR, ← hc]
      exact (h1 j hj).1 _ (S.toU s).hol _ (by positivity) (hCU s)
    · rw [D.inner_v hR hδ, ← hc]
      exact (h1 j hj).2 _ (S.toV s).hol _ (by positivity) (hCV s)
  choose gauge rot hg hrot hph using hphase
  -- bounds for the jets in the frame `P`
  have hbU (z : ℂ) (hz : ‖z‖ < R₁) (j : ℕ) (hj : j ≤ N) (s : S.U) :
      ‖P.jet j z (S.toU s).val‖ ≤ B * ‖s‖ := by
    refine (HB₁ j hj S.X S.E S.w S.h S.L R δ o P hδ z (by linarith) _ (S.toU s).hol (C * ‖s‖)
      (by positivity) (hCU s)).trans ?_
    rw [hBdef, mul_assoc]
    gcongr
    exact le_max_left _ _
  have hbV (z : ℂ) (hz : ‖z‖ < R₁) (j : ℕ) (hj : j ≤ N) (s : S.V) :
      ‖(P.sq S.L_pos hδ).jet j z (S.toV s).val‖ ≤ B * ‖s‖ := by
    refine (HB₂ j hj S.X S.E.sqK _ S.h S.L R (4 * δ) o (P.sq S.L_pos hδ) (by linarith) z
      (by linarith) _ (S.toV s).hol (C * ‖s‖) (by positivity) (hCV s)).trans ?_
    rw [hBdef, mul_assoc]
    gcongr
    exact le_max_right _ _
  refine ⟨gauge, rot, hg, hrot, fun z z' hz hz' j hj => ⟨?_, ?_⟩⟩
  · have h1 := KerLimit.line_limit (q := LaughlinGap.planarU j z z') (e' := ε / 2) S.toU
      (by simpa only [one_mul] using S.innerU) P (z := z) (z' := z') (by linarith) (by linarith) j
      (α := gauge z) (β := gauge z' * rot z' ^ j) (hg z)
      (by rw [norm_mul, norm_pow, hg, hrot, one_pow, one_mul]) hη.le hB.le
      (fun s => by simpa using ((hph z hz 0 (Nat.zero_le N)).1 s)) ((hph z' hz' j hj).1)
      (hbU z hz 0 (Nat.zero_le N)) (hbU z' hz' j hj)
      (fun k hk => by
        rw [← HolLine.planarM_one]
        exact HU S.X S.h S.area S.isArea S.geom S.L S.L_pos hL2 S.E S.w hS2 o R δ hR2 hd2 P z z' hz hz'
          k (by simpa only [one_mul] using hk) j hj)
    rw [← mul_assoc] at h1
    exact h1.trans hηε
  · have h1 := KerLimit.line_limit (q := LaughlinGap.planarV j z z') (e' := ε / 2) S.toV
      S.innerV (P.sq S.L_pos hδ) (z := z) (z' := z') (by linarith) (by linarith) j
      (α := gauge z ^ 2 * rot z) (β := gauge z' ^ 2 * rot z' ^ (j + 1))
      (by rw [norm_mul, norm_pow, hg, hrot, one_pow, one_mul])
      (by rw [norm_mul, norm_pow, norm_pow, hg, hrot, one_pow, one_pow, one_mul]) hη.le hB.le
      (fun s => by simpa using ((hph z hz 0 (Nat.zero_le N)).2 s)) ((hph z' hz' j hj).2)
      (hbV z hz 0 (Nat.zero_le N)) (hbV z' hz' j hj)
      (fun k hk => by
        rw [← HolLine.planarM_two]
        exact HV S.X S.h S.area S.isArea S.geom S.L S.L_pos hL3 S.E.sqK _ hSV o R (4 * δ) hR3
          (by linarith) (P.sq S.L_pos hδ) z z' hz hz' k hk j hj)
    rw [← mul_assoc] at h1
    exact h1.trans hηε

end LaughlinSurface
