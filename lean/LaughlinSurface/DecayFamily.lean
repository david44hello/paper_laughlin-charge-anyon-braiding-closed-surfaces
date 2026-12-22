-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.Decay
public import LaughlinSurface.Family

@[expose] public section

/-!
# Decay of the Bergman kernel with explicit dependence of the constants

The constants depend only on: the upper bound `Λ` for the curvature of the line, the bound `C₁` for
the derivatives of a finite family of smooth functions, the bound `n` for its size, the bound `C₃` for
the Gauss curvature, and the constant `Cb` of the local mean value bound.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Laplacian
open MeasureTheory Set Complex

noncomputable section

namespace LaughlinSurface

namespace HolLine

set_option maxHeartbeats 1600000 in
/-- **Exponential decay of the Bergman kernel**, measured by a finite family of smooth functions, with
constants that depend only on the listed bounds. -/
theorem bergman_decay_family (F2 : DbarL2Estimate) (Λ : ℝ) {C₁ n Cb : ℝ} (C₃ : ℝ)
    (hC₁ : 0 < C₁) (hn0 : 0 ≤ n) (hCb0 : 0 < Cb) :
    ∃ ε C L₀ : ℝ, 0 < ε ∧ 0 < C ∧ 1 ≤ L₀ ∧
      ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
      [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [MeasurableSpace X] [BorelSpace X]
      (h : SurfMetric X) (μ : Measure X) (_ : h.IsArea μ) (e : SmoothFamily X) (_ : e.Bound h C₁)
      (_ : (Fintype.card e.J : ℝ) ≤ n)
      (_ : ∀ c, HolChart c → ∀ z ∈ c.target,
        Δ (fun ζ => Real.log (h.dens c ζ)) z ≤ C₃ * h.dens c z)
      (L : ℝ) (hL : 0 < L ^ 2), L₀ ≤ L → ∀ (E : HolLine X) (w : E.HermWeight),
        w.CurvIn (h.scale (L ^ 2) hL) (3 / 4) Λ →
        (∀ s, E.IsSection s → ∀ x, (∀ y, L ^ 2 * e.D x y < 1 → ∀ i, E.dbar s i y = 0) →
          w.nsq s x ≤ Cb * (L ^ 2 * ∫ y in {y | L ^ 2 * e.D x y < 1}, w.nsq s y ∂μ)) →
        ∀ i y k, IsBergmanVector w (ENNReal.ofReal (L ^ 2) • μ) i y k →
          ∀ x, √(w.nsq k x) ≤ C * Real.exp (-(ε * (L * √(e.D x y)))) := by
  obtain ⟨T₀, hT₀0, hT₀⟩ := Embedding.exists_transition_deriv
  -- the rate of the weight
  set ε : ℝ := 1 / (32 * (1 + (8 + n) * C₁)) with hε
  have hden : 0 < 1 + (8 + n) * C₁ := by positivity
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    rw [hε, div_le_one (by positivity)]
    have : 0 ≤ (8 + n) * C₁ := by positivity
    linarith
  have hεC : ε * ((8 + n) * C₁) ≤ 1 / 32 := by
    rw [hε, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  have hεC₁ : ε ^ 2 * C₁ ≤ 1 / 32 := by
    have h1 : ε * C₁ ≤ ε * ((8 + n) * C₁) := by
      refine mul_le_mul_of_nonneg_left ?_ hε0.le
      nlinarith
    have h2 : ε * (ε * C₁) ≤ 1 * (ε * C₁) := mul_le_mul_of_nonneg_right hε1 (by positivity)
    calc ε ^ 2 * C₁ = ε * (ε * C₁) := by ring
      _ ≤ _ := by linarith
  -- the constants
  set C₂ : ℝ := 16 * (4 * T₀ ^ 2 * C₁ * Real.exp (ε * √5)) with hC₂
  set B₀ : ℝ := (2 * Real.pi) ^ 2 * Cb with hB₀
  set G : ℝ := Cb * (C₂ * B₀) with hG
  have hC₂0 : 0 < C₂ := by positivity
  have hB₀0 : 0 < B₀ := by positivity
  have hG0 : 0 < G := by positivity
  set C₄ : ℝ := (√(Cb * B₀) + √(2 * Real.pi * Cb * √G)) * Real.exp (3 * ε / 4) with hC₄
  have hC₄0 : 0 < C₄ := by positivity
  refine ⟨ε / 4, C₄, max 1 (2 * C₃ + 1), by positivity, hC₄0, le_max_left _ _, ?_⟩
  intro X _ _ _ _ _ _ _ _ h μ hμ e hb hcard hC₃ L hL hLL E w hw hCb i y k hk x
  classical
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hLL
  have hL0 : 0 < L := by linarith
  have hLC : 2 * C₃ ≤ L ^ 2 := by
    have h1 : 2 * C₃ + 1 ≤ L := (le_max_right _ _).trans hLL
    nlinarith
  set h' := h.scale (L ^ 2) hL with hh'
  set ν : Measure X := ENNReal.ofReal (L ^ 2) • μ with hν
  have hνa : h'.IsArea ν := hμ.scale hL
  have : IsFiniteMeasure ν := h'.finite_area hνa
  have hdens (c : OpenPartialHomeomorph X ℂ) (z : ℂ) : h'.dens c z = L ^ 2 * h.dens c z := rfl
  -- the mean value bound at the physical scale
  have hLB (s : E.ι → X → ℂ) (hs : E.IsSection s) (p : X)
      (hp : ∀ q, L ^ 2 * e.D p q < 1 → ∀ i, E.dbar s i q = 0) :
      w.nsq s p ≤ Cb * ∫ q in {q | L ^ 2 * e.D p q < 1}, w.nsq s q ∂ν := by
    have h1 := hCb s hs p hp
    rw [hν, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hL.le, smul_eq_mul]
    exact h1
  have hint {F : X → ℝ} (hF : Continuous F) : Integrable F ν :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
  have hLB' (s : E.ι → X → ℂ) (hs : E.IsHol s) (p : X) :
      w.nsq s p ≤ Cb * ∫ q, w.nsq s q ∂ν := by
    refine (hLB s hs.1 p fun q _ i => by rw [hs.2]; rfl).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hCb0.le
    exact setIntegral_le_integral (hint (w.continuous_nsq hs.1))
      (Filter.Eventually.of_forall fun q => w.nsq_nonneg s q)
  -- evaluation of a holomorphic section by the vector `k`
  have hpi : 0 < 2 * Real.pi := by positivity
  have heval (t : E.ι → X → ℂ) (ht : E.IsHol t) :
      ‖∫ q, w.ip k t q ∂ν‖ = 2 * Real.pi * √(w.nsq t y) := by
    have h1 := congrArg norm (hk.repr t ht)
    rw [norm_mul, norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos hpi, norm_mul, norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at h1
    rw [w.nsq_eq ht.1 hk.mem, Real.sqrt_mul (w.pos i y hk.mem).le, Real.sqrt_sq (norm_nonneg _),
      ← h1]
    field_simp
  set V := ∫ q, w.nsq k q ∂ν with hV
  have hV0 : 0 ≤ V := integral_nonneg fun q => w.nsq_nonneg k q
  -- the norm of `k` is bounded
  have hVB : V ≤ B₀ := by
    have h1 := heval k hk.hol
    simp only [w.ip_self] at h1
    rw [integral_complex_ofReal, norm_real, Real.norm_eq_abs, ← hV, abs_of_nonneg hV0] at h1
    have h2 := hLB' k hk.hol y
    rw [← hV] at h2
    have h3 : V ^ 2 ≤ (2 * Real.pi) ^ 2 * (Cb * V) := by
      rw [h1, mul_pow, Real.sq_sqrt (w.nsq_nonneg k y), ← h1]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    rcases hV0.eq_or_lt with h4 | h4
    · rw [← h4]; exact hB₀0.le
    · refine le_of_mul_le_mul_right ?_ h4
      rw [hB₀]
      calc V * V = V ^ 2 := by ring
        _ ≤ _ := h3
        _ = _ := by ring
  -- the substitute for the physical distance
  set r : X → X → ℝ := fun p q => L * √(e.D p q) with hr
  have hr0 (p q : X) : 0 ≤ r p q := by positivity
  have hr2 (p q : X) : r p q ^ 2 = L ^ 2 * e.D p q := by
    simp only [hr]; rw [mul_pow, Real.sq_sqrt (e.D_nonneg p q)]
  have hrn (p q : X) : √(e.D p q) = ‖e.Φ p - e.Φ q‖ := by
    rw [e.D_eq, Real.sqrt_sq (norm_nonneg _)]
  have hrt (p q s : X) : r p q ≤ r p s + r q s := by
    simp only [hr, hrn]
    have h1 := norm_sub_le_norm_sub_add_norm_sub (e.Φ p) (e.Φ s) (e.Φ q)
    rw [norm_sub_rev (e.Φ s) (e.Φ q)] at h1
    calc L * ‖e.Φ p - e.Φ q‖ ≤ L * (‖e.Φ p - e.Φ s‖ + ‖e.Φ q - e.Φ s‖) := by gcongr
      _ = _ := by ring
  -- the decay in terms of `r`
  change √(w.nsq k x) ≤ C₄ * Real.exp (-(ε / 4 * r x y))
  rcases lt_or_ge (r x y) 3 with hnear | hfar
  · -- points at bounded distance
    have h1 : √(w.nsq k x) ≤ √(Cb * B₀) := by
      refine Real.sqrt_le_sqrt ((hLB' k hk.hol x).trans ?_)
      exact mul_le_mul_of_nonneg_left hVB hCb0.le
    have h2 : 1 ≤ Real.exp (3 * ε / 4) * Real.exp (-(ε / 4 * r x y)) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have h3 : ε / 4 * r x y ≤ ε / 4 * 3 := mul_le_mul_of_nonneg_left hnear.le (by positivity)
      linarith
    calc √(w.nsq k x) ≤ (√(Cb * B₀) + √(2 * Real.pi * Cb * √G)) * 1 := by
          rw [mul_one]; exact h1.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
      _ ≤ (√(Cb * B₀) + √(2 * Real.pi * Cb * √G)) *
          (Real.exp (3 * ε / 4) * Real.exp (-(ε / 4 * r x y))) := by gcongr
      _ = _ := by rw [hC₄]; ring
  · -- separated points
    have hχ := SmoothFamily.cut_smooth (e := e) L x
    set g := fmul (e.cut L x) k with hg
    have hgs : E.IsSection g := hk.hol.1.fmul hχ
    obtain ⟨b, hbh, hbo⟩ := exists_projection w ν hCb0.le
      (fun s p => hLB' s.val s.hol p) hgs
    set u := g - b with hu
    have hus : E.IsSection u := hgs.sub hbh.1
    have hdu : E.dbar u = E.dbar g := by rw [hu, dbar_sub hgs hbh.1, hbh.2, sub_zero]
    have hdg (j : E.ι) (q : X) (hq : q ∈ (E.chart j).source) : E.dbar g j q =
        dbarC (fun z => (e.cut L x ((E.chart j).symm z) : ℂ)) (E.chart j q) * k j q := by
      rw [hg, dbar_fmul hχ hk.hol.1 hq, hk.hol.2]; simp
    set ψ := e.weight ε L x with hψ
    have hψs : SmoothFun ψ := e.weight_smooth ε L x
    -- the weighted estimate
    have hW := weighted_estimate F2 hνa w (c₀ := 1 / 2) (by norm_num)
      (twisted_of_curvIn hC₃ hL hLC w fun i z hz => (hw i z hz).1) hψs
      (fun c hc z hz => by
        have h1 := hb.weight_grad (ε := ε) hL0 x hc hz
        have h2 := h'.pos c hc z hz
        rw [← hdens] at h1
        have h3 : ε ^ 2 * C₁ * h'.dens c z ≤ 1 / 32 * h'.dens c z := by gcongr
        linarith)
      (fun c hc z hz => by
        have h1 := hb.weight_lap hε0.le hL1 x hc hz
        have h2 := h'.pos c hc z hz
        rw [← hdens] at h1
        have h3 : ε * (8 + Fintype.card e.J) * C₁ * h'.dens c z ≤ 1 / 32 * h'.dens c z := by
          refine mul_le_mul_of_nonneg_right (le_trans ?_ hεC) h2.le
          rw [mul_assoc]
          gcongr
        linarith) hus hbo
    have hform (q : X) : w.nsqForm h' (E.dbar u) q * Real.exp (ψ q) ≤
        4 * T₀ ^ 2 * C₁ * Real.exp (ε * √5) * w.nsq k q := by
      have hq := E.idx_mem q
      have hz := (E.chart (E.idx q)).map_source hq
      have hc := E.chart_hol (E.idx q)
      have hdp := h'.pos _ hc _ hz
      have hwp := w.pos _ q hq
      obtain ⟨g1, g2⟩ := hb.cut_grad hT₀0 hT₀ hL0 x hc hz
      rw [(E.chart (E.idx q)).left_inv hq] at g2
      rw [← hdens] at g1
      have hnn := w.nsq_nonneg k q
      rw [hdu]
      by_cases h4 : 4 < L ^ 2 * e.D x q
      · have h5 : w.nsqForm h' (E.dbar g) q = 0 := by
          simp only [HermWeight.nsqForm, hdg _ q hq, g2 h4]; simp
        rw [h5, zero_mul]; positivity
      · have h5 : Real.exp (ψ q) ≤ Real.exp (ε * √5) := by
          refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hε0.le)
          linarith [not_lt.1 h4]
        have h6 : w.nsqForm h' (E.dbar g) q ≤ 4 * T₀ ^ 2 * C₁ * w.nsq k q := by
          simp only [HermWeight.nsqForm, HermWeight.nsq, hdg _ q hq, norm_mul, mul_pow]
          set N := ‖dbarC (fun z => (e.cut L x ((E.chart (E.idx q)).symm z) : ℂ))
            (E.chart (E.idx q) q)‖ ^ 2
          set δ := h'.dens (E.chart (E.idx q)) (E.chart (E.idx q) q)
          have h7 : N * (2 / δ) ≤ 4 * T₀ ^ 2 * C₁ := by
            rw [mul_div_assoc', div_le_iff₀ hdp]; linarith
          calc w.w (E.idx q) q * (N * ‖k (E.idx q) q‖ ^ 2) * (2 / δ)
              = N * (2 / δ) * (w.w (E.idx q) q * ‖k (E.idx q) q‖ ^ 2) := by ring
            _ ≤ _ := by gcongr
        have h8 := w.nsqForm_nonneg h' (E.dbar g) q
        calc _ ≤ (4 * T₀ ^ 2 * C₁ * w.nsq k q) * Real.exp (ε * √5) := by gcongr
          _ = _ := by ring
    have hψc : Continuous fun q => Real.exp (ψ q) := Real.continuous_exp.comp hψs.continuous
    have hI : ∫ q, w.nsq u q * Real.exp (ψ q) ∂ν ≤ C₂ * B₀ := by
      refine hW.trans ?_
      have h1 : ∫ q, w.nsqForm h' (E.dbar u) q * Real.exp (ψ q) ∂ν ≤
          4 * T₀ ^ 2 * C₁ * Real.exp (ε * √5) * V := by
        rw [hV, ← integral_const_mul]
        exact integral_mono (hint ((w.continuous_nsqForm h' hus.dbar_isForm).mul hψc))
          ((hint (w.continuous_nsq hk.hol.1)).const_mul _) hform
      have h2 : (8 : ℝ) / (1 / 2) = 16 := by norm_num
      rw [h2]
      calc 16 * ∫ q, w.nsqForm h' (E.dbar u) q * Real.exp (ψ q) ∂ν
          ≤ 16 * (4 * T₀ ^ 2 * C₁ * Real.exp (ε * √5) * B₀) := by
            refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by norm_num)
            exact mul_le_mul_of_nonneg_left hVB (by positivity)
        _ = _ := by rw [hC₂]; ring
    -- `u` is holomorphic and small near `y`
    have hsep (q : X) (hq : L ^ 2 * e.D y q < 1) : r x y - 1 < r x q := by
      have h1 : r y q < 1 := by
        have := hr2 y q
        rw [← this] at hq
        exact (sq_lt_one_iff₀ (hr0 y q)).1 hq
      linarith [hrt x y q]
    have huy : w.nsq u y ≤ Cb * (Real.exp (-(ε * (r x y - 1))) * (C₂ * B₀)) := by
      refine (hLB u hus y fun q hq j => ?_).trans (mul_le_mul_of_nonneg_left ?_ hCb0.le)
      · rw [hdu]
        by_cases hj : q ∈ (E.chart j).source
        · have h1 := hsep q hq
          have h2 : 4 < L ^ 2 * e.D x q := by
            rw [← hr2]
            have h4 : (2 : ℝ) ^ 2 < r x q ^ 2 :=
              pow_lt_pow_left₀ (by linarith) (by norm_num) two_ne_zero
            linarith
          have h3 := (hb.cut_grad hT₀0 hT₀ hL0 x (E.chart_hol j)
            ((E.chart j).map_source hj)).2
          rw [(E.chart j).left_inv hj] at h3
          rw [hdg j q hj, h3 h2, zero_mul]
        · exact dbar_of_notMem _ hj
      · have hSm : MeasurableSet {q | L ^ 2 * e.D y q < 1} :=
          (isOpen_lt (continuous_const.mul (e.D_smooth y).continuous)
            continuous_const).measurableSet
        have hiu := hint ((w.continuous_nsq hus).mul hψc)
        calc ∫ q in {q | L ^ 2 * e.D y q < 1}, w.nsq u q ∂ν
            ≤ ∫ q in {q | L ^ 2 * e.D y q < 1},
              Real.exp (-(ε * (r x y - 1))) * (w.nsq u q * Real.exp (ψ q)) ∂ν := by
              refine setIntegral_mono_on (hint (w.continuous_nsq hus)).integrableOn
                (hiu.const_mul _).integrableOn hSm fun q hq => ?_
              have h1 : ε * (r x y - 1) ≤ ψ q := by
                refine mul_le_mul_of_nonneg_left ?_ hε0.le
                refine (hsep q hq).le.trans (Real.le_sqrt_of_sq_le ?_)
                rw [hr2]; linarith
              have h2 : 1 ≤ Real.exp (-(ε * (r x y - 1))) * Real.exp (ψ q) := by
                rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
              calc w.nsq u q = w.nsq u q * 1 := (mul_one _).symm
                _ ≤ w.nsq u q * (Real.exp (-(ε * (r x y - 1))) * Real.exp (ψ q)) :=
                    mul_le_mul_of_nonneg_left h2 (w.nsq_nonneg u q)
                _ = _ := by ring
          _ = Real.exp (-(ε * (r x y - 1))) *
              ∫ q in {q | L ^ 2 * e.D y q < 1}, w.nsq u q * Real.exp (ψ q) ∂ν :=
              integral_const_mul _ _
          _ ≤ Real.exp (-(ε * (r x y - 1))) * (C₂ * B₀) := by
              refine mul_le_mul_of_nonneg_left (le_trans ?_ hI) (Real.exp_pos _).le
              exact setIntegral_le_integral hiu (Filter.Eventually.of_forall fun q =>
                mul_nonneg (w.nsq_nonneg u q) (Real.exp_pos _).le)
    -- at `y` the sections `u` and `-b` agree
    have hby : w.nsq b y = w.nsq u y := by
      have h1 : e.cut L x y = 0 := by
        refine SmoothFamily.cut_eq_zero ?_
        rw [← hr2]
        have h2 : (3 : ℝ) ^ 2 ≤ r x y ^ 2 := pow_le_pow_left₀ (by norm_num) hfar 2
        linarith
      simp only [HermWeight.nsq, hu, hg, Pi.sub_apply, fmul, h1, ofReal_zero, zero_mul, zero_sub,
        norm_neg]
    -- the value of `b` at `y` controls `k` near `x`
    have hbx : w.nsq k x ≤ 2 * Real.pi * Cb * √(w.nsq b y) := by
      have h1 : ∫ q, w.ip k b q ∂ν = ∫ q, w.ip k g q ∂ν := by
        have h2 := hbo k hk.hol
        have h3 : ∀ q, w.ip k (g - b) q = w.ip k g q - w.ip k b q := fun q => by
          simp only [HermWeight.ip, Pi.sub_apply]; ring
        rw [show (fun q => w.ip k (g - b) q) = fun q => w.ip k g q - w.ip k b q from funext h3,
          integral_sub (integrable_ip w ν hk.hol.1 hgs)
          (integrable_ip w ν hk.hol.1 hbh.1)] at h2
        exact (sub_eq_zero.1 h2).symm
      have h4 : ∀ q, w.ip k g q = ((e.cut L x q * w.nsq k q : ℝ) : ℂ) := fun q => by
        have h5 : w.ip k g q = (e.cut L x q : ℂ) * w.ip k k q := by
          simp only [HermWeight.ip, hg, fmul]; ring
        rw [h5, w.ip_self]; push_cast; ring
      have h6 := heval b hbh
      rw [h1] at h6
      simp only [h4] at h6
      have hci : Continuous fun q => e.cut L x q * w.nsq k q :=
        hχ.continuous.mul (w.continuous_nsq hk.hol.1)
      have hcn (q : X) : 0 ≤ e.cut L x q * w.nsq k q :=
        mul_nonneg (SmoothFamily.cut_nonneg L x q) (w.nsq_nonneg k q)
      rw [integral_complex_ofReal, norm_real, Real.norm_eq_abs,
        abs_of_nonneg (integral_nonneg hcn)] at h6
      have h7 : ∫ q in {q | L ^ 2 * e.D x q < 1}, w.nsq k q ∂ν ≤
          ∫ q, e.cut L x q * w.nsq k q ∂ν := by
        have hSm : MeasurableSet {q | L ^ 2 * e.D x q < 1} :=
          (isOpen_lt (continuous_const.mul (e.D_smooth x).continuous)
            continuous_const).measurableSet
        calc ∫ q in {q | L ^ 2 * e.D x q < 1}, w.nsq k q ∂ν
            = ∫ q in {q | L ^ 2 * e.D x q < 1}, e.cut L x q * w.nsq k q ∂ν := by
              refine setIntegral_congr_fun hSm fun q hq => ?_
              have h8 : e.cut L x q = 1 := SmoothFamily.cut_eq_one (le_of_lt hq)
              simp only [h8, one_mul]
          _ ≤ _ := setIntegral_le_integral (hint hci) (Filter.Eventually.of_forall hcn)
      have h9 := hLB k hk.hol.1 x fun q _ i => by rw [hk.hol.2]; rfl
      calc w.nsq k x ≤ Cb * (2 * Real.pi * √(w.nsq b y)) := by
            refine h9.trans (mul_le_mul_of_nonneg_left ?_ hCb0.le)
            rw [← h6]; exact h7
        _ = _ := by ring
    -- put the estimates together
    set ρ := Real.exp (-(ε / 4 * (r x y - 1))) with hρ
    have hρ0 : 0 < ρ := Real.exp_pos _
    have hρ4 : Real.exp (-(ε * (r x y - 1))) = (ρ ^ 2) ^ 2 := by
      rw [hρ, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h1 : √(w.nsq b y) ≤ √G * ρ ^ 2 := by
      rw [hby]
      refine (Real.sqrt_le_sqrt huy).trans (le_of_eq ?_)
      rw [hρ4, show Cb * ((ρ ^ 2) ^ 2 * (C₂ * B₀)) = G * (ρ ^ 2) ^ 2 by rw [hG]; ring,
        Real.sqrt_mul hG0.le, Real.sqrt_sq (by positivity)]
    have h2 : √(w.nsq k x) ≤ √(2 * Real.pi * Cb * √G) * ρ := by
      have h3 : w.nsq k x ≤ 2 * Real.pi * Cb * √G * ρ ^ 2 := by
        calc w.nsq k x ≤ 2 * Real.pi * Cb * √(w.nsq b y) := hbx
          _ ≤ 2 * Real.pi * Cb * (√G * ρ ^ 2) := by gcongr
          _ = _ := by ring
      refine (Real.sqrt_le_sqrt h3).trans (le_of_eq ?_)
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hρ0.le]
    have h4 : ρ ≤ Real.exp (3 * ε / 4) * Real.exp (-(ε / 4 * r x y)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h5 : 3 * ε / 4 + -(ε / 4 * r x y) - -(ε / 4 * (r x y - 1)) = ε / 2 := by ring
      linarith
    calc √(w.nsq k x) ≤ √(2 * Real.pi * Cb * √G) * ρ := h2
      _ ≤ (√(Cb * B₀) + √(2 * Real.pi * Cb * √G)) *
          (Real.exp (3 * ε / 4) * Real.exp (-(ε / 4 * r x y))) := by
          gcongr
          exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
      _ = _ := by rw [hC₄]; ring

end HolLine

end LaughlinSurface
