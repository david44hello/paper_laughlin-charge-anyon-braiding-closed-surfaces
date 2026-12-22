-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.Bounds

@[expose] public section

/-!
# Holomorphic frames with prescribed length on a coordinate disc

A holomorphic line is trivial over a coordinate disc, whatever small trivializations it is given by.
Moreover, for every potential `φ` of the curvature there is a holomorphic frame `t` with
`|t|² = exp (-φ)`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Laplacian
open MeasureTheory Set Complex

noncomputable section

namespace LaughlinSurface

namespace HolLine

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {E : HolLine X}

/-- A holomorphic frame over the part of the surface that the chart `c` maps to `B`, with squared
length `exp (-φ)`. It is given by its components, like a section. -/
structure LocalFrame (w : E.HermWeight) (c : OpenPartialHomeomorph X ℂ) (B : Set ℂ)
    (φ : ℂ → ℝ) where
  t : E.ι → X → ℂ
  change : ∀ i j, ∀ z ∈ B, c.symm z ∈ (E.chart i).source → c.symm z ∈ (E.chart j).source →
    t i (c.symm z) = E.g i j (c.symm z) * t j (c.symm z)
  hol : ∀ i, ∀ z ∈ B, c.symm z ∈ (E.chart i).source →
    AnalyticAt ℂ (fun ζ => t i (c.symm ζ)) z
  norm : ∀ i, ∀ z ∈ B, c.symm z ∈ (E.chart i).source →
    w.w i (c.symm z) * ‖t i (c.symm z)‖ ^ 2 = Real.exp (-φ z)

/-- `φ` is a potential of the curvature on `B`, in the chart `c`. -/
def IsPotential (w : E.HermWeight) (c : OpenPartialHomeomorph X ℂ) (B : Set ℂ) (φ : ℂ → ℝ) :
    Prop :=
  ContDiffOn ℝ ∞ φ B ∧ ∀ z ∈ B, ∀ i, c.symm z ∈ (E.chart i).source →
    (1 / 2) * Δ φ z = w.curv i (E.chart i (c.symm z)) *
      ‖deriv (fun ζ => E.chart i (c.symm ζ)) z‖ ^ 2

/-! ### Frames in the plane, and how to glue them -/

namespace Glue

variable {ι : Type} {U : ι → Set ℂ} {G : ι → ι → ℂ → ℂ} {W : ι → ℂ → ℝ} {φ : ℂ → ℝ}
  {V V' V₁ V₂ : Set ℂ} {S T : ι → ℂ → ℂ}

/-- `T` is a holomorphic frame over `V` with squared length `exp (-φ)`, for a line given by the
transition functions `G i j` on `U i ∩ U j` and the squared lengths `W i` of the given frames. -/
structure IsFrame (U : ι → Set ℂ) (G : ι → ι → ℂ → ℂ) (W : ι → ℂ → ℝ) (φ : ℂ → ℝ) (V : Set ℂ)
    (T : ι → ℂ → ℂ) : Prop where
  change : ∀ i j, ∀ z ∈ V, z ∈ U i → z ∈ U j → T i z = G i j z * T j z
  hol : ∀ i, ∀ z ∈ V, z ∈ U i → AnalyticAt ℂ (T i) z
  norm : ∀ i, ∀ z ∈ V, z ∈ U i → W i z * ‖T i z‖ ^ 2 = Real.exp (-φ z)

namespace IsFrame

lemma mono (hT : IsFrame U G W φ V T) (h : V' ⊆ V) : IsFrame U G W φ V' T where
  change i j z hz := hT.change i j z (h hz)
  hol i z hz := hT.hol i z (h hz)
  norm i z hz := hT.norm i z (h hz)

lemma ne_zero (hT : IsFrame U G W φ V T) {i : ι} {z : ℂ} (hz : z ∈ V) (hi : z ∈ U i) :
    T i z ≠ 0 := by
  intro h0
  have h1 := hT.norm i z hz hi
  rw [h0] at h1
  simp at h1
  exact absurd h1.symm (Real.exp_ne_zero _)

lemma smul (hT : IsFrame U G W φ V T) {a : ℂ} (ha : ‖a‖ = 1) :
    IsFrame U G W φ V fun i z => a * T i z where
  change i j z hz hi hj := by rw [hT.change i j z hz hi hj]; ring
  hol i z hz hi := analyticAt_const.mul (hT.hol i z hz hi)
  norm i z hz hi := by rw [norm_mul, ha, one_mul, hT.norm i z hz hi]

/-- To be a frame is a local property. -/
lemma of_local (hU : ∀ i, IsOpen (U i)) (H : ∀ z ∈ V, ∃ V' S, IsFrame U G W φ V' S ∧ V' ∈ 𝓝 z ∧
    ∀ i, ∀ ζ ∈ V', ζ ∈ U i → T i ζ = S i ζ) : IsFrame U G W φ V T where
  change i j z hz hi hj := by
    obtain ⟨V', S, hS, hV', he⟩ := H z hz
    have hz' := mem_of_mem_nhds hV'
    rw [he i z hz' hi, he j z hz' hj, hS.change i j z hz' hi hj]
  hol i z hz hi := by
    obtain ⟨V', S, hS, hV', he⟩ := H z hz
    refine (hS.hol i z (mem_of_mem_nhds hV') hi).congr ?_
    filter_upwards [hV', (hU i).mem_nhds hi] with ζ h1 h2 using (he i ζ h1 h2).symm
  norm i z hz hi := by
    obtain ⟨V', S, hS, hV', he⟩ := H z hz
    have hz' := mem_of_mem_nhds hV'
    rw [he i z hz' hi, hS.norm i z hz' hi]

/-- Two frames of the same length over a connected open set differ by a constant of modulus one. -/
lemma unique (hU : ∀ i, IsOpen (U i)) (hcov : ∀ z ∈ V, ∃ i, z ∈ U i) (hV : IsOpen V)
    (hc : IsPreconnected V) (hS : IsFrame U G W φ V S) (hT : IsFrame U G W φ V T) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ i, ∀ z ∈ V, z ∈ U i → S i z = a * T i z := by
  rcases V.eq_empty_or_nonempty with rfl | ⟨z₁, hz₁⟩
  · exact ⟨1, norm_one, fun i z hz => absurd hz (notMem_empty z)⟩
  have : Nonempty ι := ⟨(hcov z₁ hz₁).choose⟩
  choose! k hk using hcov
  set q : ℂ → ℂ := fun z => S (k z) z / T (k z) z with hq
  have hqi (i : ι) (z : ℂ) (hz : z ∈ V) (hi : z ∈ U i) : q z = S i z / T i z := by
    have h1 := hT.change i (k z) z hz hi (hk z hz)
    have h2 := hT.ne_zero hz hi
    have h3 : G i (k z) z ≠ 0 := by
      intro h0; rw [h0, zero_mul] at h1; exact h2 h1
    rw [hS.change i (k z) z hz hi (hk z hz), h1, mul_div_mul_left _ _ h3]
  have hqn (z : ℂ) (hz : z ∈ V) : ‖q z‖ = 1 := by
    have h1 := hS.norm (k z) z hz (hk z hz)
    have h2 := hT.norm (k z) z hz (hk z hz)
    have h3 : W (k z) z ≠ 0 := by
      intro h0; rw [h0, zero_mul] at h1; exact (Real.exp_ne_zero _) h1.symm
    have h4 : ‖S (k z) z‖ ^ 2 = ‖T (k z) z‖ ^ 2 := mul_left_cancel₀ h3 (h1.trans h2.symm)
    have h5 : ‖S (k z) z‖ = ‖T (k z) z‖ :=
      (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h4
    rw [hq]
    simp only [norm_div]
    rw [h5, div_self (norm_ne_zero_iff.2 (hT.ne_zero hz (hk z hz)))]
  have hqd : DifferentiableOn ℂ q V := by
    intro z hz
    have hi := hk z hz
    have h1 : AnalyticAt ℂ (fun ζ => S (k z) ζ / T (k z) ζ) z :=
      (hS.hol _ z hz hi).fun_div (hT.hol _ z hz hi) (hT.ne_zero hz hi)
    refine (h1.differentiableAt.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hV.mem_nhds hz, (hU _).mem_nhds hi] with ζ h2 h3 using hqi _ ζ h2 h3
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hc hV hqd hz₁
    (fun z hz => by simp only [mem_ofPred_eq, Function.comp_apply]; rw [hqn z hz, hqn z₁ hz₁])
  refine ⟨q z₁, hqn z₁ hz₁, fun i z hz hi => ?_⟩
  have h1 := hconst hz
  simp only [Function.const_apply] at h1
  rw [← h1, hqi i z hz hi, div_mul_cancel₀ _ (hT.ne_zero hz hi)]

/-- Gluing two frames whose domains have a connected intersection. -/
lemma exists_union (hU : ∀ i, IsOpen (U i)) (hcov : ∀ z ∈ V₁, ∃ i, z ∈ U i) (h₁ : IsOpen V₁)
    (h₂ : IsOpen V₂) (hc : IsPreconnected (V₁ ∩ V₂)) (hS : IsFrame U G W φ V₁ S)
    (hT : IsFrame U G W φ V₂ T) : ∃ T', IsFrame U G W φ (V₁ ∪ V₂) T' := by
  classical
  obtain ⟨a, ha, h⟩ := unique hU (fun z hz => hcov z hz.1) (h₁.inter h₂) hc
    (hS.mono inter_subset_left) (hT.mono inter_subset_right)
  refine ⟨fun i z => if z ∈ V₁ then S i z else a * T i z, of_local hU fun z hz => ?_⟩
  by_cases hz₁ : z ∈ V₁
  · exact ⟨V₁, S, hS, h₁.mem_nhds hz₁, fun i ζ hζ _ => ite_eq_left hζ⟩
  · refine ⟨V₂, _, hT.smul ha, h₂.mem_nhds (hz.resolve_left hz₁), fun i ζ hζ hi => ?_⟩
    by_cases hζ₁ : ζ ∈ V₁
    · simp only [ite_eq_left hζ₁]; exact h i ζ ⟨hζ₁, hζ⟩ hi
    · simp only [ite_eq_right hζ₁]

/-- Gluing over parallel strips of a convex set. -/
lemma exists_of_strips (hU : ∀ i, IsOpen (U i)) (hcov : ∀ z ∈ V, ∃ i, z ∈ U i) (hV : IsOpen V)
    (hc : Convex ℝ V) (l : ℂ →L[ℝ] ℝ) {a b η : ℝ} (hη : 0 < η) (ha : ∀ z ∈ V, a < l z)
    (hb : ∀ z ∈ V, l z < b)
    (H : ∀ s : ℝ, ∃ T, IsFrame U G W φ (V ∩ (l ⁻¹' Ioo (s - η) (s + η))) T) :
    ∃ T, IsFrame U G W φ V T := by
  have key (n : ℕ) : ∃ T, IsFrame U G W φ (V ∩ (l ⁻¹' Iio (a + n * η))) T := by
    induction n with
    | zero =>
      obtain ⟨T, hT⟩ := H 0
      refine ⟨T, hT.mono ?_⟩
      rintro z ⟨hz, hz'⟩
      simp only [mem_preimage, mem_Iio, Nat.cast_zero, zero_mul, add_zero] at hz'
      exact absurd hz' (ha z hz).not_gt
    | succ n ih =>
      obtain ⟨S, hS⟩ := ih
      obtain ⟨T, hT⟩ := H (a + n * η)
      have hconv : Convex ℝ ((V ∩ (l ⁻¹' Iio (a + n * η))) ∩
          (V ∩ (l ⁻¹' Ioo (a + n * η - η) (a + n * η + η)))) :=
        (hc.inter ((convex_Iio _).is_linear_preimage l.isBoundedLinearMap.toIsLinearMap)).inter
          (hc.inter ((convex_Ioo _ _).is_linear_preimage l.isBoundedLinearMap.toIsLinearMap))
      obtain ⟨T', hT'⟩ := exists_union hU (fun z hz => hcov z hz.1)
        (hV.inter (isOpen_Iio.preimage l.continuous)) (hV.inter (isOpen_Ioo.preimage l.continuous))
        hconv.isPreconnected hS hT
      refine ⟨T', hT'.mono ?_⟩
      rintro z ⟨hz, hz'⟩
      simp only [mem_preimage, mem_Iio, Nat.cast_add, Nat.cast_one] at hz'
      by_cases h : l z < a + n * η
      · exact Or.inl ⟨hz, h⟩
      · refine Or.inr ⟨hz, ?_, ?_⟩ <;> linarith [not_lt.1 h]
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / η)
  obtain ⟨T, hT⟩ := key n
  refine ⟨T, hT.mono fun z hz => ⟨hz, ?_⟩⟩
  rw [div_lt_iff₀ hη] at hn
  simp only [mem_preimage, mem_Iio]
  linarith [hb z hz]

/-- If frames exist locally on `V`, there is one on every disc whose closure is in `V`. -/
lemma exists_ball_of_closedBall (hU : ∀ i, IsOpen (U i)) (hcov : ∀ z ∈ V, ∃ i, z ∈ U i)
    (H : ∀ z ∈ V, ∃ ε > 0, ∃ T, IsFrame U G W φ (Metric.ball z ε) T) {z₀ : ℂ} {ρ : ℝ}
    (hρ : Metric.closedBall z₀ ρ ⊆ V) : ∃ T, IsFrame U G W φ (Metric.ball z₀ ρ) T := by
  obtain ⟨δ, hδ, hL⟩ := lebesgue_number_lemma_of_metric_sUnion
    (c := {V' | IsOpen V' ∧ ∃ T, IsFrame U G W φ V' T}) (isCompact_closedBall z₀ ρ)
    (fun t ht => ht.1) (fun z hz => by
      obtain ⟨ε, hε, hT⟩ := H z (hρ hz)
      exact ⟨Metric.ball z ε, ⟨Metric.isOpen_ball, hT⟩, Metric.mem_ball_self hε⟩)
  have hsub : Metric.ball z₀ ρ ⊆ Metric.closedBall z₀ ρ := Metric.ball_subset_closedBall
  have hη : 0 < δ / 4 := by positivity
  have hre (z : ℂ) (hz : z ∈ Metric.ball z₀ ρ) : |z.re - z₀.re| < ρ := by
    rw [mem_ball_iff_norm] at hz
    exact lt_of_le_of_lt (by simpa using abs_re_le_norm (z - z₀)) hz
  have him (z : ℂ) (hz : z ∈ Metric.ball z₀ ρ) : |z.im - z₀.im| < ρ := by
    rw [mem_ball_iff_norm] at hz
    exact lt_of_le_of_lt (by simpa using abs_im_le_norm (z - z₀)) hz
  refine exists_of_strips hU (fun z hz => hcov z (hρ (hsub hz))) Metric.isOpen_ball
    (convex_ball z₀ ρ) reCLM (a := z₀.re - ρ) (b := z₀.re + ρ) hη
    (fun z hz => by have := abs_lt.1 (hre z hz); simp only [reCLM_apply]; linarith)
    (fun z hz => by have := abs_lt.1 (hre z hz); simp only [reCLM_apply]; linarith) fun s => ?_
  refine exists_of_strips hU (fun z hz => hcov z (hρ (hsub hz.1)))
    (Metric.isOpen_ball.inter (isOpen_Ioo.preimage reCLM.continuous))
    ((convex_ball z₀ ρ).inter
      ((convex_Ioo _ _).is_linear_preimage reCLM.isBoundedLinearMap.toIsLinearMap))
    imCLM (a := z₀.im - ρ) (b := z₀.im + ρ) hη
    (fun z hz => by have := abs_lt.1 (him z hz.1); simp only [imCLM_apply]; linarith)
    (fun z hz => by have := abs_lt.1 (him z hz.1); simp only [imCLM_apply]; linarith) fun s' => ?_
  rcases (Metric.ball z₀ ρ ∩ reCLM ⁻¹' Ioo (s - δ / 4) (s + δ / 4) ∩
    imCLM ⁻¹' Ioo (s' - δ / 4) (s' + δ / 4)).eq_empty_or_nonempty with h0 | ⟨z, hz⟩
  · rw [h0]
    exact ⟨fun _ _ => 0, ⟨fun _ _ z hz => absurd hz (notMem_empty z),
      fun _ z hz => absurd hz (notMem_empty z), fun _ z hz => absurd hz (notMem_empty z)⟩⟩
  · obtain ⟨V', ⟨-, T, hT⟩, hV'⟩ := hL z (hsub hz.1.1)
    refine ⟨T, hT.mono fun ζ hζ => hV' ?_⟩
    obtain ⟨⟨-, h1, h2⟩, h3, h4⟩ := hz
    obtain ⟨⟨-, k1, k2⟩, k3, k4⟩ := hζ
    simp only [reCLM_apply, imCLM_apply] at h1 h2 h3 h4 k1 k2 k3 k4
    rw [mem_ball_iff_norm]
    have e1 : |(ζ - z).re| < δ / 2 := by rw [sub_re, abs_lt]; constructor <;> linarith
    have e2 : |(ζ - z).im| < δ / 2 := by rw [sub_im, abs_lt]; constructor <;> linarith
    linarith [norm_le_abs_re_add_abs_im (ζ - z)]

/-- If frames exist locally on a disc, there is one on the whole disc. -/
lemma exists_ball (hU : ∀ i, IsOpen (U i)) {z₀ : ℂ} {r : ℝ}
    (hcov : ∀ z ∈ Metric.ball z₀ r, ∃ i, z ∈ U i)
    (H : ∀ z ∈ Metric.ball z₀ r, ∃ ε > 0, ∃ T, IsFrame U G W φ (Metric.ball z ε) T) :
    ∃ T, IsFrame U G W φ (Metric.ball z₀ r) T := by
  rcases le_or_gt r 0 with hr | hr
  · rw [Metric.ball_eq_empty.2 hr]
    exact ⟨fun _ _ => 0, ⟨fun _ _ z hz => absurd hz (notMem_empty z),
      fun _ z hz => absurd hz (notMem_empty z), fun _ z hz => absurd hz (notMem_empty z)⟩⟩
  have hz₀ : z₀ ∈ Metric.ball z₀ r := Metric.mem_ball_self hr
  obtain ⟨i₀, hi₀⟩ := hcov z₀ hz₀
  obtain ⟨ε, hε, T₀, hT₀⟩ := H z₀ hz₀
  have hm₀ := Metric.mem_ball_self (x := z₀) hε
  -- frames on smaller discs, all with the same value at the centre
  have h1 (ρ : ℝ) (h0 : 0 < ρ) (hρ : ρ < r) :
      ∃ T, IsFrame U G W φ (Metric.ball z₀ ρ) T ∧ T i₀ z₀ = T₀ i₀ z₀ := by
    obtain ⟨T, hT⟩ := exists_ball_of_closedBall hU hcov H (Metric.closedBall_subset_ball hρ)
    have hsm : IsPreconnected (Metric.ball z₀ (min ρ ε)) := (convex_ball _ _).isPreconnected
    obtain ⟨a, ha, h⟩ := unique hU
      (fun z hz => hcov z (Metric.ball_subset_ball ((min_le_left _ _).trans hρ.le) hz))
      Metric.isOpen_ball hsm (hT₀.mono (Metric.ball_subset_ball (min_le_right _ _)))
      (hT.mono (Metric.ball_subset_ball (min_le_left _ _)))
    exact ⟨_, hT.smul ha, (h i₀ z₀ (Metric.mem_ball_self (lt_min h0 hε)) hi₀).symm⟩
  choose! F hF hF₀ using h1
  have h2 (ρ ρ' : ℝ) (h0 : 0 < ρ) (hle : ρ ≤ ρ') (hρ' : ρ' < r) (i : ι) (z : ℂ)
      (hz : z ∈ Metric.ball z₀ ρ) (hi : z ∈ U i) : F ρ i z = F ρ' i z := by
    have h0' : 0 < ρ' := h0.trans_le hle
    have hρ : ρ < r := hle.trans_lt hρ'
    have hm := Metric.mem_ball_self (x := z₀) h0
    obtain ⟨a, -, h⟩ := unique hU
      (fun z hz => hcov z (Metric.ball_subset_ball hρ.le hz)) Metric.isOpen_ball
      (convex_ball _ _).isPreconnected (hF ρ h0 hρ)
      ((hF ρ' h0' hρ').mono (Metric.ball_subset_ball hle))
    have h3 := h i₀ z₀ hm hi₀
    rw [hF₀ ρ h0 hρ, hF₀ ρ' h0' hρ'] at h3
    have h4 : a = 1 := by
      have h5 := hT₀.ne_zero hm₀ hi₀
      exact (mul_right_cancel₀ h5 ((one_mul _).trans h3)).symm
    rw [h i z hz hi, h4, one_mul]
  refine ⟨fun i z => F ((‖z - z₀‖ + r) / 2) i z, of_local hU fun z hz => ?_⟩
  rw [mem_ball_iff_norm] at hz
  have hn := norm_nonneg (z - z₀)
  set ρ := (‖z - z₀‖ + r) / 2 with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρr : ρ < r := by rw [hρ]; linarith
  refine ⟨Metric.ball z₀ ρ, F ρ, hF ρ hρ0 hρr, Metric.isOpen_ball.mem_nhds ?_, fun i ζ hζ hi => ?_⟩
  · rw [mem_ball_iff_norm, hρ]; linarith
  · have hζ' := hζ
    rw [mem_ball_iff_norm] at hζ'
    have hn' := norm_nonneg (ζ - z₀)
    have g1 : 0 < (‖ζ - z₀‖ + r) / 2 := by positivity
    have g2 : (‖ζ - z₀‖ + r) / 2 < r := by linarith
    have g3 : ζ ∈ Metric.ball z₀ ((‖ζ - z₀‖ + r) / 2) := by
      rw [mem_ball_iff_norm]; linarith
    rcases le_total ((‖ζ - z₀‖ + r) / 2) ρ with hle | hle
    · exact h2 _ _ g1 hle hρr i ζ g3 hi
    · exact (h2 _ _ hρ0 hle g2 i ζ hζ hi).symm

end IsFrame

end Glue

/-! ### Frames near a point -/

section near

variable {c : OpenPartialHomeomorph X ℂ} {z : ℂ}

lemma isOpen_dom (c : OpenPartialHomeomorph X ℂ) (i : E.ι) :
    IsOpen {z | z ∈ c.target ∧ c.symm z ∈ (E.chart i).source} :=
  c.isOpen_inter_preimage_symm (E.chart i).open_source

/-- The transition functions are holomorphic in every holomorphic chart. -/
lemma analyticAt_g (hc : HolChart c) (hz : z ∈ c.target) {i j : E.ι}
    (hi : c.symm z ∈ (E.chart i).source) (hj : c.symm z ∈ (E.chart j).source) :
    AnalyticAt ℂ (fun ζ => E.g i j (c.symm ζ)) z := by
  have hx := c.map_target hz
  have h1 := trans_analyticAt hc (E.chart_hol i) hx hi
  rw [c.right_inv hz] at h1
  have h2 : AnalyticAt ℂ (fun ζ => E.g i j ((E.chart i).symm ζ)) (E.chart i (c.symm z)) :=
    (E.g_hol i j).analyticAt (((E.chart i).symm.trans (E.chart j)).open_source.mem_nhds
      (mem_trans_source hi hj))
  have hev := ev_trans (c' := E.chart i) hx hi
  rw [c.right_inv hz] at hev
  refine (AnalyticAt.comp (g := fun ζ => E.g i j ((E.chart i).symm ζ))
    (f := fun ζ => E.chart i (c.symm ζ)) h2 h1).congr ?_
  filter_upwards [hev] with ζ hζ
  simp only [Function.comp_apply, hζ.2]

/-- The logarithm of the squared length of a frame, in any holomorphic chart. -/
lemma contDiffAt_log_w (w : E.HermWeight) (hc : HolChart c) (hz : z ∈ c.target) {i : E.ι}
    (hi : c.symm z ∈ (E.chart i).source) :
    ContDiffAt ℝ ∞ (fun ζ => -Real.log (w.w i (c.symm ζ))) z ∧
      (1 / 2) * Δ (fun ζ => -Real.log (w.w i (c.symm ζ))) z =
        w.curv i (E.chart i (c.symm z)) *
          ‖deriv (fun ζ => E.chart i (c.symm ζ)) z‖ ^ 2 := by
  have hx := c.map_target hz
  have h1 := trans_analyticAt hc (E.chart_hol i) hx hi
  rw [c.right_inv hz] at h1
  have hz' := (E.chart i).map_source hi
  have h2 : ContDiffAt ℝ ∞ (fun ζ => -Real.log (w.w i ((E.chart i).symm ζ)))
      (E.chart i (c.symm z)) :=
    (((w.smooth i).contDiffAt ((E.chart i).open_target.mem_nhds hz')).log
      (w.pos i _ ((E.chart i).map_target hz')).ne').neg
  have hev := ev_trans (c' := E.chart i) hx hi
  rw [c.right_inv hz] at hev
  have hev' : (fun ζ => -Real.log (w.w i (c.symm ζ))) =ᶠ[𝓝 z]
      fun ζ => (fun ξ => -Real.log (w.w i ((E.chart i).symm ξ))) (E.chart i (c.symm ζ)) := by
    filter_upwards [hev] with ζ hζ
    simp only [hζ.2]
  refine ⟨?_, ?_⟩
  · refine ContDiffAt.congr_of_eventuallyEq ?_ hev'
    exact ContDiffAt.comp (g := fun ξ => -Real.log (w.w i ((E.chart i).symm ξ)))
      (f := fun ζ => E.chart i (c.symm ζ)) z h2 ((h1.contDiffAt (n := ∞)).restrict_scalars ℝ)
  · rw [(InnerProductSpace.laplacian_congr_nhds hev').eq_of_nhds,
      laplacian_comp_hol (f := fun ξ => -Real.log (w.w i ((E.chart i).symm ξ)))
        (φ := fun ζ => E.chart i (c.symm ζ)) (h2.of_le (by simp)) h1, HermWeight.curv]
    ring

/-- Near every point of the disc there is a frame with the prescribed length. -/
lemma exists_frame_near (w : E.HermWeight) (hc : HolChart c) {B : Set ℂ} (hBo : IsOpen B)
    (hB : B ⊆ c.target) {φ : ℂ → ℝ} (hφ : IsPotential w c B φ) (hz : z ∈ B) :
    ∃ ε > 0, ∃ T, Glue.IsFrame
      (fun i : E.ι => {z | z ∈ c.target ∧ c.symm z ∈ (E.chart i).source})
      (fun i j z => E.g i j (c.symm z)) (fun i z => w.w i (c.symm z)) φ (Metric.ball z ε) T := by
  obtain ⟨i₀, hi₀⟩ := E.cover (c.symm z)
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 (hBo.inter (isOpen_dom c i₀)) z ⟨hz, hB hz, hi₀⟩
  have hharm : InnerProductSpace.HarmonicOnNhd
      ((fun ζ => -Real.log (w.w i₀ (c.symm ζ))) - φ) (Metric.ball z ε) := by
    have h1 (ζ : ℂ) (hζ : ζ ∈ Metric.ball z ε) :
        ContDiffAt ℝ 2 (fun ζ => -Real.log (w.w i₀ (c.symm ζ))) ζ ∧ ContDiffAt ℝ 2 φ ζ ∧
          Δ (fun ζ => -Real.log (w.w i₀ (c.symm ζ))) ζ = Δ φ ζ := by
      obtain ⟨h2, h3, h4⟩ := hsub hζ
      obtain ⟨h5, h6⟩ := contDiffAt_log_w w hc h3 h4
      refine ⟨h5.of_le (by simp), (hφ.1.contDiffAt (hBo.mem_nhds h2)).of_le (by simp), ?_⟩
      have h7 := hφ.2 ζ h2 i₀ h4
      linarith
    intro ζ hζ
    refine ⟨(h1 ζ hζ).1.sub (h1 ζ hζ).2.1, ?_⟩
    filter_upwards [Metric.isOpen_ball.mem_nhds hζ] with ξ hξ
    obtain ⟨h2, h3, h4⟩ := h1 ξ hξ
    rw [ContDiffAt.laplacian_sub h2 h3, h4, sub_self]; rfl
  obtain ⟨F, hF, hFre⟩ := hharm.exists_analyticOnNhd_ball_re_eq
  refine ⟨ε, hε, fun j ζ => E.g j i₀ (c.symm ζ) * exp (F ζ / 2), ⟨?_, ?_, ?_⟩⟩
  · intro i j ζ hζ hi hj
    obtain ⟨-, h3, h4⟩ := hsub hζ
    rw [← E.cocycle i j i₀ (c.symm ζ) ⟨⟨hi.2, hj.2⟩, h4⟩]; ring
  · intro i ζ hζ hi
    obtain ⟨-, h3, h4⟩ := hsub hζ
    exact (analyticAt_g hc h3 hi.2 h4).mul ((hF ζ hζ).div_const).cexp
  · intro i ζ hζ hi
    obtain ⟨-, h3, h4⟩ := hsub hζ
    have h5 := w.change i i₀ (c.symm ζ) ⟨hi.2, h4⟩
    have h6 : (F ζ).re = -Real.log (w.w i₀ (c.symm ζ)) - φ ζ := hFre hζ
    have h7 := w.pos i₀ _ h4
    have h8 : ‖exp (F ζ / 2)‖ ^ 2 = Real.exp (F ζ).re := by
      rw [norm_exp, ← Real.exp_nat_mul]
      congr 1
      have : (F ζ / 2).re = (F ζ).re / 2 := by
        rw [show (F ζ / 2) = F ζ / ((2 : ℝ) : ℂ) by norm_num, div_ofReal_re]
      rw [this]; push_cast; ring
    rw [norm_mul, mul_pow, ← mul_assoc, ← h5, h8, h6, sub_eq_add_neg, Real.exp_add, Real.exp_neg,
      Real.exp_log h7, ← mul_assoc, mul_inv_cancel₀ h7.ne', one_mul]

end near

/-- Every potential on a coordinate disc comes from a holomorphic frame. -/
theorem exists_localFrame (w : E.HermWeight) {c : OpenPartialHomeomorph X ℂ} (hc : HolChart c)
    {z₀ : ℂ} {r : ℝ} (hB : Metric.ball z₀ r ⊆ c.target) {φ : ℂ → ℝ}
    (hφ : IsPotential w c (Metric.ball z₀ r) φ) :
    Nonempty (LocalFrame w c (Metric.ball z₀ r) φ) := by
  obtain ⟨T, hT⟩ := Glue.IsFrame.exists_ball (isOpen_dom (E := E) c) (z₀ := z₀) (r := r)
    (fun z hz => ⟨E.idx (c.symm z), hB hz, E.idx_mem _⟩)
    fun z hz => exists_frame_near w hc Metric.isOpen_ball hB hφ hz
  refine ⟨⟨fun i x => T i (c x), fun i j z hz hi hj => ?_, fun i z hz hi => ?_,
    fun i z hz hi => ?_⟩⟩
  · rw [c.right_inv (hB hz)]
    exact hT.change i j z hz ⟨hB hz, hi⟩ ⟨hB hz, hj⟩
  · refine (hT.hol i z hz ⟨hB hz, hi⟩).congr ?_
    filter_upwards [c.open_target.mem_nhds (hB hz)] with ζ hζ
    rw [c.right_inv hζ]
  · rw [c.right_inv (hB hz)]
    exact hT.norm i z hz ⟨hB hz, hi⟩

end HolLine

end LaughlinSurface
