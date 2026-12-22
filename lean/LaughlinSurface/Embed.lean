-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.Bounds

@[expose] public section

/-!
# Finitely many smooth functions that replace the distance

On a compact surface there are finitely many smooth real functions `F j` such that
`N x y = (∑ j, (F j x - F j y)²)^(1/2)` is comparable with the distance. Unlike the distance, `N²` is
smooth, so it can be used in weights and cutoffs.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Laplacian
open MeasureTheory Set Complex

noncomputable section

namespace LaughlinSurface

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

open Classical in
/-- A function on the plane, moved to the surface by a chart and extended by zero. -/
def ext (c : OpenPartialHomeomorph X ℂ) (G : ℂ → ℝ) (x : X) : ℝ :=
  if x ∈ c.source then G (c x) else 0

lemma ext_of_mem {c : OpenPartialHomeomorph X ℂ} (G : ℂ → ℝ) {x : X} (hx : x ∈ c.source) :
    ext c G x = G (c x) := if_pos hx

lemma ext_smooth [T2Space X] [IsManifold 𝓘(ℂ) ω X] {c : OpenPartialHomeomorph X ℂ}
    (hc : HolChart c) {G : ℂ → ℝ} (hG : ContDiff ℝ ∞ G) {K : Set ℂ} (hK : IsCompact K)
    (hKc : K ⊆ c.target) (hGK : ∀ z ∉ K, G z = 0) : SmoothFun (ext c G) := by
  refine smoothFun_of_local fun x => ?_
  by_cases hx : x ∈ c.source
  · refine ⟨c, hc, hx, hG.contDiffAt.congr_of_eventuallyEq ?_⟩
    filter_upwards [c.open_target.mem_nhds (c.map_source hx)] with z hz
    rw [ext_of_mem G (c.map_target hz), c.right_inv hz]
  · refine ⟨chartAt ℂ x, holChart_chartAt x, mem_chart_source ℂ x, ?_⟩
    have hK' : IsCompact (c.symm '' K) := hK.image_of_continuousOn (c.continuousOn_symm.mono hKc)
    have hxK : x ∉ c.symm '' K := by
      rintro ⟨z, hz, rfl⟩; exact hx (c.map_target (hKc hz))
    have hnhds : (c.symm '' K)ᶜ ∈ 𝓝 x := hK'.isClosed.isOpen_compl.mem_nhds hxK
    have hcont : ContinuousAt (chartAt ℂ x).symm (chartAt ℂ x x) :=
      (chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x)
    have hnhds' : (chartAt ℂ x).symm ⁻¹' (c.symm '' K)ᶜ ∈ 𝓝 (chartAt ℂ x x) := by
      refine hcont.preimage_mem_nhds ?_
      rwa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hnhds'] with z hz
    unfold ext
    split_ifs with h
    · refine hGK _ fun hmem => hz ⟨_, hmem, c.left_inv h⟩
    · rfl

variable (X) in
/-- Finitely many smooth functions, together with a finite family of coordinate discs that cover the
surface and on which the coordinates themselves are among the functions. -/
structure Embedding where
  J : Type
  [fintype : Fintype J]
  F : J → X → ℝ
  smooth : ∀ j, SmoothFun (F j)
  /-- centres of the discs -/
  t : Finset X
  r : X → ℝ
  r_pos : ∀ p, 0 < r p
  disc : ∀ p, Metric.closedBall (chartAt ℂ p p) (3 * r p) ⊆ (chartAt ℂ p).target
  cover : ∀ x, ∃ p ∈ t, x ∈ (chartAt ℂ p).source ∧
    chartAt ℂ p x ∈ Metric.ball (chartAt ℂ p p) (r p)
  bump : X → J
  re : X → J
  im : X → J
  bump_ne : ∀ p ∈ t, ∀ x, F (bump p) x ≠ 0 → x ∈ (chartAt ℂ p).source
  eq_one : ∀ p ∈ t, ∀ x ∈ (chartAt ℂ p).source,
    chartAt ℂ p x ∈ Metric.closedBall (chartAt ℂ p p) (2 * r p) → F (bump p) x = 1
  re_eq : ∀ p ∈ t, ∀ x ∈ (chartAt ℂ p).source,
    F (re p) x = F (bump p) x * (chartAt ℂ p x).re
  im_eq : ∀ p ∈ t, ∀ x ∈ (chartAt ℂ p).source,
    F (im p) x = F (bump p) x * (chartAt ℂ p x).im

attribute [instance] Embedding.fintype

theorem exists_embedding [T2Space X] [CompactSpace X] [Nonempty X] [IsManifold 𝓘(ℂ) ω X] :
    Nonempty (Embedding X) := by
  classical
  have hr (p : X) : ∃ r > 0, Metric.closedBall (chartAt ℂ p p) (3 * r) ⊆ (chartAt ℂ p).target := by
    obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      ((chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p))
    exact ⟨r / 3, by positivity, by rwa [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]⟩
  choose r hr0 hrt using hr
  let U : X → Set X := fun p =>
    (chartAt ℂ p).source ∩ chartAt ℂ p ⁻¹' Metric.ball (chartAt ℂ p p) (r p)
  have hU (p : X) : U p ∈ 𝓝 p := Filter.inter_mem (chart_source_mem_nhds ℂ p)
    (((chartAt ℂ p).continuousAt (mem_chart_source ℂ p)).preimage_mem_nhds
      (Metric.ball_mem_nhds _ (hr0 p)))
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover U hU
  let b : (p : X) → ContDiffBump (chartAt ℂ p p) := fun p =>
    ⟨2 * r p, 3 * r p, by linarith [hr0 p], by linarith [hr0 p]⟩
  have hb (p : X) : ContDiff ℝ ∞ (b p) := (b p).contDiff
  have hbK (p : X) (z : ℂ) (hz : z ∉ Metric.closedBall (chartAt ℂ p p) (3 * r p)) :
      b p z = 0 := by
    apply (b p).zero_of_le_dist
    simp only [Metric.mem_closedBall, not_le] at hz
    exact hz.le
  have hne : Nonempty t := by
    obtain ⟨x⟩ := ‹Nonempty X›
    have hx : x ∈ ⋃ p ∈ t, U p := by rw [ht]; trivial
    simp only [mem_iUnion] at hx
    obtain ⟨p, hp, _⟩ := hx
    exact ⟨⟨p, hp⟩⟩
  let G : X → Fin 3 → ℂ → ℝ := fun p => ![fun z => b p z, fun z => b p z * z.re,
    fun z => b p z * z.im]
  have hsm (p : X) (k : Fin 3) : SmoothFun (ext (chartAt ℂ p) (G p k)) := by
    refine ext_smooth (holChart_chartAt p) ?_ (isCompact_closedBall _ _) (hrt p) ?_
    · fin_cases k
      · exact hb p
      · exact (hb p).mul reCLM.contDiff
      · exact (hb p).mul imCLM.contDiff
    · intro z hz
      fin_cases k <;> simp [G, hbK p z hz]
  let q : X → t := fun p => if h : p ∈ t then ⟨p, h⟩ else Classical.arbitrary t
  have hq (p : X) (hp : p ∈ t) : (q p : X) = p := by simp [q, hp]
  refine ⟨{
    J := t × Fin 3
    F := fun j => ext (chartAt ℂ (j.1 : X)) (G j.1 j.2)
    smooth := fun j => hsm j.1 j.2
    t := t
    r := r
    r_pos := hr0
    disc := hrt
    cover := ?_
    bump := fun p => (q p, 0)
    re := fun p => (q p, 1)
    im := fun p => (q p, 2)
    bump_ne := ?_
    eq_one := ?_
    re_eq := ?_
    im_eq := ?_ }⟩
  · intro x
    have hx : x ∈ ⋃ p ∈ t, U p := by rw [ht]; trivial
    simp only [mem_iUnion] at hx
    obtain ⟨p, hp, h1, h2⟩ := hx
    exact ⟨p, hp, h1, h2⟩
  · intro p hp x hx
    simp only [hq p hp] at hx
    by_contra hn
    exact hx (if_neg hn)
  · intro p hp x hx hxb
    simp only [hq p hp]
    rw [ext_of_mem _ hx]
    exact (b p).one_of_mem_closedBall hxb
  · intro p hp x hx
    simp only [hq p hp]
    rw [ext_of_mem _ hx, ext_of_mem _ hx]
    rfl
  · intro p hp x hx
    simp only [hq p hp]
    rw [ext_of_mem _ hx, ext_of_mem _ hx]
    rfl

namespace Embedding

variable (e : Embedding X)

/-- The map to a Euclidean space given by the functions. -/
def Φ (x : X) : EuclideanSpace ℝ e.J := WithLp.toLp 2 fun j => e.F j x

/-- The smooth square of the substitute for the distance. -/
def D (x y : X) : ℝ := ∑ j, (e.F j x - e.F j y) ^ 2

lemma D_eq (x y : X) : e.D x y = ‖e.Φ x - e.Φ y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [D, Φ]

lemma D_nonneg (x y : X) : 0 ≤ e.D x y := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma D_comm (x y : X) : e.D x y = e.D y x := by
  simp only [D]; exact Finset.sum_congr rfl fun j _ => by ring

lemma term_le (x y : X) (j : e.J) : (e.F j x - e.F j y) ^ 2 ≤ e.D x y :=
  Finset.single_le_sum (f := fun j => (e.F j x - e.F j y) ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)

lemma F_continuous [IsManifold 𝓘(ℂ) ω X] (j : e.J) : Continuous (e.F j) := (e.smooth j).continuous

lemma D_continuous [IsManifold 𝓘(ℂ) ω X] : Continuous fun p : X × X => e.D p.1 p.2 :=
  continuous_finsetSum _ fun j _ => (((e.F_continuous j).comp continuous_fst).sub
    ((e.F_continuous j).comp continuous_snd)).pow 2

lemma D_smooth (x : X) : SmoothFun (e.D x) := fun c hc => by
  simp only [D]
  exact ContDiffOn.sum fun j _ => (contDiffOn_const.sub (e.smooth j c hc)).pow 2

/-- The functions separate points. -/
lemma eq_of_D_eq_zero {x y : X} (h : e.D x y = 0) : x = y := by
  have hj (j : e.J) : e.F j x = e.F j y := by
    have h1 := e.term_le x y j
    rw [h] at h1
    have h2 := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h1 (sq_nonneg _))
    linarith
  obtain ⟨p, hp, hxs, hxb⟩ := e.cover x
  have hx1 : e.F (e.bump p) x = 1 := e.eq_one p hp x hxs
    (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [e.r_pos p]) hxb))
  have hy1 : e.F (e.bump p) y = 1 := by rw [← hj, hx1]
  have hys : y ∈ (chartAt ℂ p).source := e.bump_ne p hp y (by rw [hy1]; exact one_ne_zero)
  have h1 := hj (e.re p)
  have h2 := hj (e.im p)
  rw [e.re_eq p hp x hxs, e.re_eq p hp y hys, hx1, hy1, one_mul, one_mul] at h1
  rw [e.im_eq p hp x hxs, e.im_eq p hp y hys, hx1, hy1, one_mul, one_mul] at h2
  exact (chartAt ℂ p).injOn hxs hys (Complex.ext h1 h2)

/-- On a coordinate disc the substitute dominates the coordinate distance. -/
lemma chart_le_D {p : X} (hp : p ∈ e.t) {x y : X} (hx : x ∈ (chartAt ℂ p).source)
    (hy : y ∈ (chartAt ℂ p).source)
    (hxb : chartAt ℂ p x ∈ Metric.closedBall (chartAt ℂ p p) (2 * e.r p))
    (hyb : chartAt ℂ p y ∈ Metric.closedBall (chartAt ℂ p p) (2 * e.r p)) :
    ‖chartAt ℂ p x - chartAt ℂ p y‖ ^ 2 ≤ 2 * e.D x y := by
  have h1 := e.term_le x y (e.re p)
  have h2 := e.term_le x y (e.im p)
  rw [e.re_eq p hp x hx, e.re_eq p hp y hy, e.eq_one p hp x hx hxb, e.eq_one p hp y hy hyb,
    one_mul, one_mul] at h1
  rw [e.im_eq p hp x hx, e.im_eq p hp y hy, e.eq_one p hp x hx hxb, e.eq_one p hp y hy hyb,
    one_mul, one_mul] at h2
  rw [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im]
  nlinarith

/-- On a coordinate disc the substitute is at most a multiple of the coordinate distance. -/
lemma exists_lipschitz (p : X) : ∃ K, 0 < K ∧
    ∀ z ∈ Metric.closedBall (chartAt ℂ p p) (3 * e.r p),
      ∀ z' ∈ Metric.closedBall (chartAt ℂ p p) (3 * e.r p), HolChart (chartAt ℂ p) →
      e.D ((chartAt ℂ p).symm z) ((chartAt ℂ p).symm z') ≤ K * ‖z - z'‖ ^ 2 := by
  by_cases hhol : HolChart (chartAt ℂ p)
  swap
  · exact ⟨1, one_pos, fun _ _ _ _ h => absurd h hhol⟩
  set c := chartAt ℂ p
  set B := Metric.closedBall (c p) (3 * e.r p) with hB
  have hj (j : e.J) : ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ B, ∀ z' ∈ B,
      |e.F j (c.symm z) - e.F j (c.symm z')| ≤ K * ‖z - z'‖ := by
    have hs := e.smooth j c hhol
    have hcd : ContinuousOn (fderiv ℝ fun z => e.F j (c.symm z)) B :=
      (hs.continuousOn_fderiv_of_isOpen c.open_target (by simp)).mono (e.disc p)
    obtain ⟨K, hK⟩ := (isCompact_closedBall (c p) (3 * e.r p)).exists_bound_of_continuousOn hcd
    refine ⟨max K 0, le_max_right _ _, fun z hz z' hz' => ?_⟩
    have := (convex_closedBall (c p) (3 * e.r p)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := fun z => e.F j (c.symm z)) (C := max K 0)
      (fun ζ hζ => (hs.contDiffAt (c.open_target.mem_nhds (e.disc p hζ))).differentiableAt
        (by simp)) (fun ζ hζ => (hK ζ hζ).trans (le_max_left _ _)) hz' hz
    simpa using this
  choose K hK0 hK using hj
  refine ⟨∑ j, K j ^ 2 + 1, by positivity, fun z hz z' hz' _ => ?_⟩
  calc e.D (c.symm z) (c.symm z') ≤ ∑ j, K j ^ 2 * ‖z - z'‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← sq_abs, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hK j z hz z' hz') 2
    _ = (∑ j, K j ^ 2) * ‖z - z'‖ ^ 2 := by rw [Finset.sum_mul]
    _ ≤ _ := by nlinarith [sq_nonneg ‖z - z'‖]

/-- A bounded function of two points that is Lipschitz in coordinates near the diagonal is at most a
multiple of the substitute. The Riemannian distance is such a function. -/
theorem exists_dist_le [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℂ) ω X] (d : X → X → ℝ) {M : ℝ}
    (hM : ∀ x y, d x y ≤ M)
    (hd : ∀ c, HolChart c → ∀ p ∈ c.source, ∃ K, ∃ U ∈ 𝓝 p, ∀ x ∈ U, ∀ y ∈ U,
      d x y ≤ K * ‖c x - c y‖) :
    ∃ K, 0 < K ∧ ∀ x y, d x y ≤ K * √(e.D x y) := by
  have hloc (a : X × X) : ∃ V ∈ 𝓝 a, ∃ K, 0 ≤ K ∧ ∀ b ∈ V, d b.1 b.2 ≤ K * √(e.D b.1 b.2) := by
    obtain ⟨p, q⟩ := a
    by_cases hpq : p = q
    · subst hpq
      obtain ⟨k, hk, hks, hkb⟩ := e.cover p
      obtain ⟨K, U, hU, hKU⟩ := hd _ (holChart_chartAt k) p hks
      have hW : (chartAt ℂ k).source ∩
          chartAt ℂ k ⁻¹' Metric.ball (chartAt ℂ k k) (e.r k) ∩ U ∈ 𝓝 p :=
        Filter.inter_mem (Filter.inter_mem ((chartAt ℂ k).open_source.mem_nhds hks)
          (((chartAt ℂ k).continuousAt hks).preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hkb))) hU
      refine ⟨_, prod_mem_nhds hW hW, 2 * |K|, by positivity, ?_⟩
      rintro ⟨x, y⟩ ⟨⟨⟨hx, hxb⟩, hxU⟩, ⟨⟨hy, hyb⟩, hyU⟩⟩
      have hsub : Metric.ball (chartAt ℂ k k) (e.r k) ⊆
          Metric.closedBall (chartAt ℂ k k) (2 * e.r k) :=
        Metric.ball_subset_closedBall.trans
          (Metric.closedBall_subset_closedBall (by linarith [e.r_pos k]))
      have h1 := e.chart_le_D hk hx hy (hsub hxb) (hsub hyb)
      have h2 : ‖chartAt ℂ k x - chartAt ℂ k y‖ ≤ 2 * √(e.D x y) := by
        refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
        rw [mul_pow, Real.sq_sqrt (e.D_nonneg x y)]
        linarith [e.D_nonneg x y]
      calc d x y ≤ K * ‖chartAt ℂ k x - chartAt ℂ k y‖ := hKU x hxU y hyU
        _ ≤ |K| * ‖chartAt ℂ k x - chartAt ℂ k y‖ :=
            mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg _)
        _ ≤ |K| * (2 * √(e.D x y)) := mul_le_mul_of_nonneg_left h2 (abs_nonneg K)
        _ = _ := by ring
    · have hpos : 0 < e.D p q := lt_of_le_of_ne (e.D_nonneg p q)
        fun h => hpq (e.eq_of_D_eq_zero h.symm)
      have hs : 0 < √(e.D p q) := Real.sqrt_pos.2 hpos
      have hev : ∀ᶠ b : X × X in 𝓝 (p, q), √(e.D p q) / 2 < √(e.D b.1 b.2) :=
        (Real.continuous_sqrt.comp e.D_continuous).continuousAt.eventually
          (lt_mem_nhds (by simp only [Function.comp_apply]; linarith))
      refine ⟨_, hev, |M| * (2 / √(e.D p q)), by positivity, fun b hb => ?_⟩
      have hb' : √(e.D p q) / 2 < √(e.D b.1 b.2) := hb
      calc d b.1 b.2 ≤ |M| := (hM _ _).trans (le_abs_self M)
        _ = |M| * (2 / √(e.D p q)) * (√(e.D p q) / 2) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hb'.le (by positivity)
  choose V hV K hK0 hK using hloc
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover V hV
  refine ⟨∑ a ∈ t, K a + 1, add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun a _ => hK0 a) one_pos,
    fun x y => ?_⟩
  have hx : (x, y) ∈ ⋃ a ∈ t, V a := by rw [ht]; trivial
  simp only [mem_iUnion] at hx
  obtain ⟨a, ha, hm⟩ := hx
  refine (hK a _ hm).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  linarith [Finset.single_le_sum (f := K) (fun a _ => hK0 a) ha]

end Embedding

end LaughlinSurface
