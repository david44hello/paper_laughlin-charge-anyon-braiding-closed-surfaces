-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.Vanish
public import LaughlinSurface.PointWeight

@[expose] public section

/-!
# The line `𝓛(-p)`

The line whose sections are the sections of `𝓛` that vanish at the point `p`. Its trivializations are
those of `𝓛` away from `p`, with the same frames, and one around `p`, whose frame is the frame of `𝓛`
times the coordinate that vanishes at `p`. A weight that vanishes at `p` like `|z|²` turns the metric of
`𝓛` into a smooth metric on this line.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Laplacian
open MeasureTheory Set Complex

noncomputable section

namespace LaughlinSurface

namespace PointLine

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-! ### Charts and components of sections -/

/-- The restriction of a holomorphic chart to an open set is a holomorphic chart. -/
lemma holChart_restr {c : OpenPartialHomeomorph X ℂ} (hc : HolChart c) {U : Set X} (hU : IsOpen U) :
    HolChart (c.restr U) :=
  restr_mem_maximalAtlas (contDiffGroupoid ω 𝓘(ℂ)) hc hU

/-- The transition function of a frame with itself is one. -/
lemma g_self (E : HolLine X) {i : E.ι} {x : X} (hx : x ∈ (E.chart i).source) : E.g i i x = 1 := by
  have h1 := E.cocycle i i i x ⟨⟨hx, hx⟩, hx⟩
  exact mul_left_cancel₀ (E.g_ne i i x ⟨hx, hx⟩) (h1.trans (mul_one _).symm)

/-- The transition functions are holomorphic in every holomorphic chart. -/
lemma g_analyticAt (E : HolLine X) {c : OpenPartialHomeomorph X ℂ} (hc : HolChart c) {x : X}
    (hx : x ∈ c.source) {i j : E.ι} (hi : x ∈ (E.chart i).source) (hj : x ∈ (E.chart j).source) :
    AnalyticAt ℂ (fun z => E.g i j (c.symm z)) (c x) := by
  have h1 := trans_analyticAt hc (E.chart_hol i) hx hi
  have h2 : AnalyticAt ℂ (fun ζ => E.g i j ((E.chart i).symm ζ)) (E.chart i (c.symm (c x))) := by
    rw [c.left_inv hx]
    exact (E.g_hol i j).analyticAt (((E.chart i).symm.trans (E.chart j)).open_source.mem_nhds
      (mem_trans_source hi hj))
  refine (AnalyticAt.comp (g := fun ζ => E.g i j ((E.chart i).symm ζ))
    (f := fun ζ => E.chart i (c.symm ζ)) h2 h1).congr ?_
  filter_upwards [ev_trans (c' := E.chart i) hx hi] with ζ hζ
  simp only [Function.comp_apply, hζ.2]

/-- Components that are holomorphic functions of the coordinates form a holomorphic section. -/
lemma isHol_of {E : HolLine X} {s : E.ι → X → ℂ}
    (hd : ∀ i, ∀ x ∈ (E.chart i).source,
      AnalyticAt ℂ (fun z => s i ((E.chart i).symm z)) (E.chart i x))
    (hch : ∀ i j, ∀ x ∈ (E.chart i).source ∩ (E.chart j).source, s i x = E.g i j x * s j x)
    (h0 : ∀ i, ∀ x ∉ (E.chart i).source, s i x = 0) : E.IsHol s := by
  refine ⟨⟨fun i z hz => ?_, hch, h0⟩, ?_⟩
  · have h1 := hd i _ ((E.chart i).map_target hz)
    rw [(E.chart i).right_inv hz] at h1
    exact ((h1.contDiffAt (n := ∞)).restrict_scalars ℝ).contDiffWithinAt
  · funext i x
    by_cases hx : x ∈ (E.chart i).source
    · rw [HolLine.dbar_of_mem s hx]
      exact dbarC_of_hol (hd i x hx).differentiableAt
    · exact HolLine.dbar_of_notMem s hx

/-- A component of a holomorphic section is analytic in the coordinate. -/
lemma comp_analyticAt {E : HolLine X} {s : E.ι → X → ℂ} (hs : E.IsHol s) {i : E.ι} {x : X}
    (hx : x ∈ (E.chart i).source) :
    AnalyticAt ℂ (fun z => s i ((E.chart i).symm z)) (E.chart i x) :=
  (hs.differentiableOn i).analyticAt ((E.chart i).open_target.mem_nhds ((E.chart i).map_source hx))

/-- A component of a holomorphic section, in another holomorphic chart. -/
lemma comp_analyticAt' {E : HolLine X} {s : E.ι → X → ℂ} (hs : E.IsHol s) {i : E.ι}
    {c : OpenPartialHomeomorph X ℂ} (hc : HolChart c) {x : X} (hx : x ∈ c.source)
    (hi : x ∈ (E.chart i).source) : AnalyticAt ℂ (fun z => s i (c.symm z)) (c x) := by
  have h1 := trans_analyticAt hc (E.chart_hol i) hx hi
  have h2 : AnalyticAt ℂ (fun ζ => s i ((E.chart i).symm ζ)) (E.chart i (c.symm (c x))) := by
    rw [c.left_inv hx]; exact comp_analyticAt hs hi
  refine (AnalyticAt.comp (g := fun ζ => s i ((E.chart i).symm ζ))
    (f := fun ζ => E.chart i (c.symm ζ)) h2 h1).congr ?_
  filter_upwards [ev_trans (c' := E.chart i) hx hi] with ζ hζ
  simp only [Function.comp_apply, hζ.2]

lemma val_hol {E : HolLine X} (s : HolLine.HolSpace E) : E.IsHol s.val :=
  Subtype.property (p := (· ∈ E.holSections)) s

lemma val_ext {E : HolLine X} {s t : HolLine.HolSpace E} (h : s.val = t.val) : s = t :=
  Subtype.ext h

/-! ### Inclusions of lines -/

/-- A holomorphic map between two lines, given by its matrix in the frames: the frame `e' a` of `E'`
goes to `G i a · e i`. -/
structure Incl (E' E : HolLine X) where
  G : E.ι → E'.ι → X → ℂ
  hol : ∀ i a x, x ∈ (E.chart i).source → x ∈ (E'.chart a).source →
    AnalyticAt ℂ (fun z => G i a ((E.chart i).symm z)) (E.chart i x)
  left : ∀ i j a x, x ∈ (E.chart i).source → x ∈ (E.chart j).source → x ∈ (E'.chart a).source →
    G i a x = E.g i j x * G j a x
  right : ∀ i a b x, x ∈ (E.chart i).source → x ∈ (E'.chart a).source → x ∈ (E'.chart b).source →
    G i b x = G i a x * E'.g a b x

namespace Incl

variable {E' E : HolLine X} (T : Incl E' E)

open Classical in
/-- The image of a section, in components. -/
def app (s : E'.ι → X → ℂ) (i : E.ι) (x : X) : ℂ :=
  if x ∈ (E.chart i).source then T.G i (E'.idx x) x * s (E'.idx x) x else 0

lemma app_of_notMem (s : E'.ι → X → ℂ) {i : E.ι} {x : X} (hx : x ∉ (E.chart i).source) :
    T.app s i x = 0 := ite_eq_right hx

lemma app_idx (s : E'.ι → X → ℂ) {i : E.ι} {x : X} (hx : x ∈ (E.chart i).source) :
    T.app s i x = T.G i (E'.idx x) x * s (E'.idx x) x := ite_eq_left hx

/-- The image of a section can be computed in every frame. -/
lemma app_eq {s : E'.ι → X → ℂ} (hs : E'.IsSection s) {i : E.ι} {a : E'.ι} {x : X}
    (hi : x ∈ (E.chart i).source) (ha : x ∈ (E'.chart a).source) :
    T.app s i x = T.G i a x * s a x := by
  have h0 := E'.idx_mem x
  rw [T.app_idx s hi, hs.change _ a x ⟨h0, ha⟩, T.right i _ a x hi h0 ha]
  ring

lemma app_ev {s : E'.ι → X → ℂ} (hs : E'.IsSection s) {i : E.ι} {a : E'.ι} {x : X}
    (hi : x ∈ (E.chart i).source) (ha : x ∈ (E'.chart a).source) :
    (fun z => T.app s i ((E.chart i).symm z)) =ᶠ[𝓝 (E.chart i x)]
      (fun z => T.G i a ((E.chart i).symm z)) * ((fun z => s a ((E'.chart a).symm z)) ∘
        fun z => E'.chart a ((E.chart i).symm z)) := by
  filter_upwards [ev_trans (c' := E'.chart a) hi ha] with z hz
  simp only [Pi.mul_apply, Function.comp_apply, hz.2]
  exact T.app_eq hs hz.1.1 hz.1.2

lemma app_hol {s : E'.ι → X → ℂ} (hs : E'.IsHol s) : E.IsHol (T.app s) := by
  refine isHol_of (fun i x hx => ?_) (fun i j x hx => ?_) fun i x hx => T.app_of_notMem s hx
  · have ha := E'.idx_mem x
    refine AnalyticAt.congr ?_ (T.app_ev hs.1 hx ha).symm
    refine (T.hol i _ x hx ha).mul (AnalyticAt.comp ?_
      (trans_analyticAt (E.chart_hol i) (E'.chart_hol _) hx ha))
    rw [(E.chart i).left_inv hx]
    exact comp_analyticAt hs ha
  · have ha := E'.idx_mem x
    rw [T.app_eq hs.1 hx.1 ha, T.app_eq hs.1 hx.2 ha, T.left i j _ x hx.1 hx.2 ha, mul_assoc]

/-- The map on holomorphic sections. -/
def map : HolLine.HolSpace E' →ₗ[ℂ] HolLine.HolSpace E where
  toFun s := ⟨T.app s.val, T.app_hol (val_hol s)⟩
  map_add' s t := by
    refine val_ext ?_
    funext i x
    change T.app (s.val + t.val) i x = T.app s.val i x + T.app t.val i x
    by_cases hx : x ∈ (E.chart i).source
    · simp only [T.app_idx _ hx, Pi.add_apply]; ring
    · simp only [T.app_of_notMem _ hx, add_zero]
  map_smul' b s := by
    refine val_ext ?_
    funext i x
    change T.app (b • s.val) i x = b * T.app s.val i x
    by_cases hx : x ∈ (E.chart i).source
    · simp only [T.app_idx _ hx, Pi.smul_apply, smul_eq_mul]; ring
    · simp only [T.app_of_notMem _ hx, mul_zero]

lemma map_val (s : HolLine.HolSpace E') : (T.map s).val = T.app s.val := rfl

/-- The map between the lines `𝓛² ⊗ K`. -/
def sqK : Incl E'.sqK E.sqK where
  G i a x := T.G i a x ^ 2 * deriv (fun z => E'.chart a ((E.chart i).symm z)) (E.chart i x)
  hol i a x hi ha := by
    have hi' : x ∈ (E.chart i).source := hi
    have ha' : x ∈ (E'.chart a).source := ha
    have h1 := trans_analyticAt (E.chart_hol i) (E'.chart_hol a) hi' ha'
    refine (((T.hol i a x hi' ha').pow 2).mul h1.deriv).congr ?_
    filter_upwards [(E.chart i).open_target.mem_nhds ((E.chart i).map_source hi')] with z hz
    change T.G i a ((E.chart i).symm z) ^ 2 * _ = T.G i a ((E.chart i).symm z) ^ 2 *
      deriv (fun z => E'.chart a ((E.chart i).symm z)) (E.chart i ((E.chart i).symm z))
    rw [(E.chart i).right_inv hz]
  left i j a x hi hj ha := by
    change T.G i a x ^ 2 * deriv (fun z => E'.chart a ((E.chart i).symm z)) (E.chart i x) =
      (E.g i j x ^ 2 * deriv (fun z => E.chart j ((E.chart i).symm z)) (E.chart i x)) *
        (T.G j a x ^ 2 * deriv (fun z => E'.chart a ((E.chart j).symm z)) (E.chart j x))
    rw [T.left i j a x hi hj ha,
      deriv_trans_trans (E.chart_hol i) (E.chart_hol j) (E'.chart_hol a) hi hj ha]
    ring
  right i a b x hi ha hb := by
    change T.G i b x ^ 2 * deriv (fun z => E'.chart b ((E.chart i).symm z)) (E.chart i x) =
      (T.G i a x ^ 2 * deriv (fun z => E'.chart a ((E.chart i).symm z)) (E.chart i x)) *
        (E'.g a b x ^ 2 * deriv (fun z => E'.chart b ((E'.chart a).symm z)) (E'.chart a x))
    rw [T.right i a b x hi ha hb,
      deriv_trans_trans (E.chart_hol i) (E'.chart_hol a) (E'.chart_hol b) hi ha hb]
    ring

/-- The map multiplies the squared lengths by the function `wt`. -/
def Scales (w : E.HermWeight) (w' : E'.HermWeight) (wt : X → ℝ) : Prop :=
  ∀ i a x, x ∈ (E.chart i).source → x ∈ (E'.chart a).source →
    w.w i x * ‖T.G i a x‖ ^ 2 = wt x * w'.w a x

variable {T} {w : E.HermWeight} {w' : E'.HermWeight} {wt : X → ℝ}

lemma Scales.nsq (h : T.Scales w w' wt) (s : E'.ι → X → ℂ) (x : X) :
    w.nsq (T.app s) x = wt x * w'.nsq s x := by
  have h1 := h (E.idx x) (E'.idx x) x (E.idx_mem x) (E'.idx_mem x)
  rw [HolLine.HermWeight.nsq, HolLine.HermWeight.nsq, T.app_idx s (E.idx_mem x), norm_mul, mul_pow,
    ← mul_assoc, h1, mul_assoc]

lemma Scales.sqK (h : T.Scales w w' wt) (H : SurfMetric X) :
    T.sqK.Scales (w.sqK H) (w'.sqK H) (fun x => wt x ^ 2) := by
  intro i a x hi ha
  have hi' : x ∈ (E.chart i).source := hi
  have ha' : x ∈ (E'.chart a).source := ha
  change w.w i x ^ 2 * (2 / H.dens (E.chart i) (E.chart i x)) *
    ‖T.G i a x ^ 2 * deriv (fun z => E'.chart a ((E.chart i).symm z)) (E.chart i x)‖ ^ 2 =
      wt x ^ 2 * (w'.w a x ^ 2 * (2 / H.dens (E'.chart a) (E'.chart a x)))
  have hne := norm_ne_zero_iff.2 (deriv_trans_ne_zero (E.chart_hol i) (E'.chart_hol a) hi' ha')
  have hd := (H.pos _ (E'.chart_hol a) _ ((E'.chart a).map_source ha')).ne'
  rw [H.change _ _ (E.chart_hol i) (E'.chart_hol a) x ⟨hi', ha'⟩, norm_mul, norm_pow,
    ← mul_assoc (wt x ^ 2), ← mul_pow, ← h i a x hi' ha']
  field_simp

/-- The map is compatible with the pair map. -/
lemma app_wronskian {s t : E'.ι → X → ℂ} (hs : E'.IsHol s) (ht : E'.IsHol t) :
    T.sqK.app (HolLine.wronskian s t) = HolLine.wronskian (T.app s) (T.app t) := by
  funext i x
  by_cases hi : x ∈ (E.chart i).source
  swap
  · rw [HolLine.wronskian_of_notMem _ _ hi]; exact T.sqK.app_of_notMem _ hi
  have ha := E'.idx_mem x
  set a := E'.idx x with hadef
  have hG := (T.hol i a x hi ha).differentiableAt
  have hφ := (trans_analyticAt (E.chart_hol i) (E'.chart_hol a) hi ha).differentiableAt
  have key {u : E'.ι → X → ℂ} (hu : E'.IsHol u) :
      deriv (fun z => T.app u i ((E.chart i).symm z)) (E.chart i x) =
        deriv (fun z => T.G i a ((E.chart i).symm z)) (E.chart i x) * u a x +
          T.G i a x * (deriv (fun z => u a ((E'.chart a).symm z)) (E'.chart a x) *
            deriv (fun z => E'.chart a ((E.chart i).symm z)) (E.chart i x)) := by
    have hS : DifferentiableAt ℂ (fun z => u a ((E'.chart a).symm z))
        (E'.chart a ((E.chart i).symm (E.chart i x))) := by
      rw [(E.chart i).left_inv hi]; exact hu.differentiableAt ha
    have hSφ : DifferentiableAt ℂ ((fun z => u a ((E'.chart a).symm z)) ∘
        fun z => E'.chart a ((E.chart i).symm z)) (E.chart i x) :=
      DifferentiableAt.comp (g := fun z => u a ((E'.chart a).symm z))
        (f := fun z => E'.chart a ((E.chart i).symm z)) _ hS hφ
    rw [(T.app_ev hu.1 hi ha).deriv_eq, deriv_mul hG hSφ, deriv_comp (E.chart i x) hS hφ]
    simp only [Function.comp_apply, (E.chart i).left_inv hi, (E'.chart a).left_inv ha]
  have h1 : T.sqK.app (HolLine.wronskian s t) i x =
      T.G i a x ^ 2 * deriv (fun z => E'.chart a ((E.chart i).symm z)) (E.chart i x) *
        HolLine.wronskian s t a x :=
    T.sqK.app_eq (i := i) (a := a) (HolLine.wronskian_hol hs ht).1 hi ha
  rw [h1, HolLine.wronskian_of_mem _ _ hi, HolLine.wronskian_of_mem _ _ ha, key hs, key ht,
    T.app_eq hs.1 hi ha, T.app_eq ht.1 hi ha]
  ring

/-- The order of the image is the order of the section plus the order of the map. -/
lemma app_ord {s : E'.ι → X → ℂ} (hs : E'.IsHol s) {i : E.ι} {a : E'.ι} {q : X}
    (hi : q ∈ (E.chart i).source) (ha : q ∈ (E'.chart a).source) :
    E.ordAt (T.app s) q = E'.ordAt s q +
      analyticOrderAt (fun z => T.G i a ((E.chart i).symm z)) (E.chart i q) := by
  have hφ := trans_analyticAt (E.chart_hol i) (E'.chart_hol a) hi ha
  have hS : AnalyticAt ℂ (fun z => s a ((E'.chart a).symm z))
      (E'.chart a ((E.chart i).symm (E.chart i q))) := by
    rw [(E.chart i).left_inv hi]; exact comp_analyticAt hs ha
  have hSφ : AnalyticAt ℂ ((fun z => s a ((E'.chart a).symm z)) ∘
      fun z => E'.chart a ((E.chart i).symm z)) (E.chart i q) :=
    AnalyticAt.comp (g := fun z => s a ((E'.chart a).symm z))
      (f := fun z => E'.chart a ((E.chart i).symm z)) hS hφ
  rw [HolLine.ordAt_eq (T.app_hol hs) hi, HolLine.ordAt_eq hs ha,
    analyticOrderAt_congr (T.app_ev hs.1 hi ha),
    analyticOrderAt_mul (T.hol i a q hi ha) hSφ, add_comm]
  congr 1
  have h1 := analyticOrderAt_comp_of_deriv_ne_zero
    (f := fun z => s a ((E'.chart a).symm z)) hφ
    (deriv_trans_ne_zero (E.chart_hol i) (E'.chart_hol a) hi ha)
  rw [h1, (E.chart i).left_inv hi]

end Incl

/-! ### The line `𝓛(-p)` -/

/-- A small coordinate disc around `p`, inside one trivialization of the line. -/
structure Disc (E : HolLine X) (p : X) where
  c : OpenPartialHomeomorph X ℂ
  hc : HolChart c
  i₀ : E.ι
  V : Set X
  isOpen : IsOpen V
  mem : p ∈ V
  sub : V ⊆ c.source
  sub' : V ⊆ (E.chart i₀).source

namespace Disc

variable {E : HolLine X} {p : X} (D : Disc E p)

/-- The coordinate that vanishes at `p`. -/
def m (x : X) : ℂ := D.c x - D.c p

lemma m_ne {x : X} (hx : x ∈ D.c.source) (hxp : x ≠ p) : D.m x ≠ 0 :=
  sub_ne_zero.2 fun h => hxp (D.c.injOn hx (D.sub D.mem) h)

lemma m_analyticAt {d : OpenPartialHomeomorph X ℂ} (hd : HolChart d) {x : X} (hx : x ∈ d.source)
    (hx' : x ∈ D.c.source) : AnalyticAt ℂ (fun z => D.m (d.symm z)) (d x) :=
  (trans_analyticAt hd D.hc hx hx').sub analyticAt_const

/-- The trivializing charts: the old ones away from `p`, and the disc around `p`. -/
def chart : Option E.ι → OpenPartialHomeomorph X ℂ
  | some i => (E.chart i).restr {p}ᶜ
  | none => D.c.restr D.V

/-- The transition functions for the old frames `e i` and the frame `m · e i₀`. -/
def g : Option E.ι → Option E.ι → X → ℂ
  | some i, some j, x => E.g i j x
  | some i, none, x => E.g i D.i₀ x * D.m x
  | none, some j, x => E.g D.i₀ j x * (D.m x)⁻¹
  | none, none, _ => 1

/-- The old and the new frames, expressed in the frames of `𝓛`. -/
def G (i : E.ι) : Option E.ι → X → ℂ
  | some k, x => E.g i k x
  | none, x => E.g i D.i₀ x * D.m x

variable [T2Space X]

lemma mem_some {i : E.ι} {x : X} :
    x ∈ (D.chart (some i)).source ↔ x ∈ (E.chart i).source ∧ x ≠ p := by
  change x ∈ ((E.chart i).restr {p}ᶜ).source ↔ _
  rw [OpenPartialHomeomorph.restr_source' _ _ isOpen_compl_singleton]
  rfl

omit [T2Space X] in
lemma mem_none {x : X} : x ∈ (D.chart none).source ↔ x ∈ D.V := by
  change x ∈ (D.c.restr D.V).source ↔ _
  rw [OpenPartialHomeomorph.restr_source' _ _ D.isOpen]
  exact ⟨And.right, fun h => ⟨D.sub h, h⟩⟩

lemma chart_hol : ∀ a, HolChart (D.chart a)
  | some i => holChart_restr (E.chart_hol i) isOpen_compl_singleton
  | none => holChart_restr D.hc D.isOpen

lemma g_an {d : OpenPartialHomeomorph X ℂ} (hd : HolChart d) {x : X} (hx : x ∈ d.source) :
    ∀ {a b : Option E.ι}, x ∈ (D.chart a).source → x ∈ (D.chart b).source →
      AnalyticAt ℂ (fun z => D.g a b (d.symm z)) (d x)
  | some i, some j, ha, hb => g_analyticAt E hd hx (D.mem_some.1 ha).1 (D.mem_some.1 hb).1
  | some i, none, ha, hb => (g_analyticAt E hd hx (D.mem_some.1 ha).1
      (D.sub' (D.mem_none.1 hb))).mul (D.m_analyticAt hd hx (D.sub (D.mem_none.1 hb)))
  | none, some j, ha, hb => (g_analyticAt E hd hx (D.sub' (D.mem_none.1 ha))
      (D.mem_some.1 hb).1).mul ((D.m_analyticAt hd hx (D.sub (D.mem_none.1 ha))).inv (by
        rw [d.left_inv hx]; exact D.m_ne (D.sub (D.mem_none.1 ha)) (D.mem_some.1 hb).2))
  | none, none, _, _ => analyticAt_const

lemma G_an {d : OpenPartialHomeomorph X ℂ} (hd : HolChart d) {x : X} (hx : x ∈ d.source) {i : E.ι}
    (hi : x ∈ (E.chart i).source) :
    ∀ {a : Option E.ι}, x ∈ (D.chart a).source → AnalyticAt ℂ (fun z => D.G i a (d.symm z)) (d x)
  | some _, ha => g_analyticAt E hd hx hi (D.mem_some.1 ha).1
  | none, ha => (g_analyticAt E hd hx hi (D.sub' (D.mem_none.1 ha))).mul
      (D.m_analyticAt hd hx (D.sub (D.mem_none.1 ha)))

lemma g_ne : ∀ (a b : Option E.ι), ∀ x ∈ (D.chart a).source ∩ (D.chart b).source, D.g a b x ≠ 0
  | some i, some j, x, hx => E.g_ne i j x ⟨(D.mem_some.1 hx.1).1, (D.mem_some.1 hx.2).1⟩
  | some i, none, x, hx => mul_ne_zero
      (E.g_ne i _ x ⟨(D.mem_some.1 hx.1).1, D.sub' (D.mem_none.1 hx.2)⟩)
      (D.m_ne (D.sub (D.mem_none.1 hx.2)) (D.mem_some.1 hx.1).2)
  | none, some j, x, hx => mul_ne_zero
      (E.g_ne _ j x ⟨D.sub' (D.mem_none.1 hx.1), (D.mem_some.1 hx.2).1⟩)
      (inv_ne_zero (D.m_ne (D.sub (D.mem_none.1 hx.1)) (D.mem_some.1 hx.2).2))
  | none, none, _, _ => one_ne_zero

/-- The transition functions are quotients of the frames `G i a`. -/
lemma G_right {i : E.ι} {x : X} (hi : x ∈ (E.chart i).source) :
    ∀ {a b : Option E.ι}, x ∈ (D.chart a).source → x ∈ (D.chart b).source →
      D.G i b x = D.G i a x * D.g a b x
  | some k, some l, ha, hb =>
    (E.cocycle i k l x ⟨⟨hi, (D.mem_some.1 ha).1⟩, (D.mem_some.1 hb).1⟩).symm
  | some k, none, ha, hb => by
    have h1 := E.cocycle i k D.i₀ x ⟨⟨hi, (D.mem_some.1 ha).1⟩, D.sub' (D.mem_none.1 hb)⟩
    change E.g i D.i₀ x * D.m x = E.g i k x * (E.g k D.i₀ x * D.m x)
    rw [← h1, mul_assoc]
  | none, some l, ha, hb => by
    have h1 := E.cocycle i D.i₀ l x ⟨⟨hi, D.sub' (D.mem_none.1 ha)⟩, (D.mem_some.1 hb).1⟩
    have h2 := D.m_ne (D.sub (D.mem_none.1 ha)) (D.mem_some.1 hb).2
    change E.g i l x = E.g i D.i₀ x * D.m x * (E.g D.i₀ l x * (D.m x)⁻¹)
    rw [← h1]
    field_simp
  | none, none, _, _ => (mul_one _).symm

lemma cocycle : ∀ (a b d : Option E.ι),
    ∀ x ∈ (D.chart a).source ∩ (D.chart b).source ∩ (D.chart d).source,
      D.g a b x * D.g b d x = D.g a d x
  | some i, b, d, x, hx => by
    have hi := (D.mem_some.1 hx.1.1).1
    have h1 (e : Option E.ι) (he : x ∈ (D.chart e).source) : D.g (some i) e x = D.G i e x := by
      cases e <;> rfl
    rw [h1 b hx.1.2, h1 d hx.2, ← D.G_right hi hx.1.2 hx.2]
  | none, none, d, x, hx => one_mul _
  | none, some j, none, x, hx => by
    have h0 := D.sub' (D.mem_none.1 hx.1.1)
    have h1 := E.cocycle D.i₀ j D.i₀ x ⟨⟨h0, (D.mem_some.1 hx.1.2).1⟩, h0⟩
    have h2 := D.m_ne (D.sub (D.mem_none.1 hx.1.1)) (D.mem_some.1 hx.1.2).2
    rw [g_self E h0] at h1
    change E.g D.i₀ j x * (D.m x)⁻¹ * (E.g j D.i₀ x * D.m x) = 1
    rw [mul_mul_mul_comm, h1, one_mul, inv_mul_cancel₀ h2]
  | none, some j, some k, x, hx => by
    have h0 := D.sub' (D.mem_none.1 hx.1.1)
    have h1 := E.cocycle D.i₀ j k x ⟨⟨h0, (D.mem_some.1 hx.1.2).1⟩, (D.mem_some.1 hx.2).1⟩
    change E.g D.i₀ j x * (D.m x)⁻¹ * E.g j k x = E.g D.i₀ k x * (D.m x)⁻¹
    rw [← h1]; ring

/-- The line `𝓛(-p)`. -/
def line : HolLine X where
  ι := Option E.ι
  chart := D.chart
  chart_hol := D.chart_hol
  cover x := by
    by_cases hx : x = p
    · exact ⟨none, D.mem_none.2 (hx ▸ D.mem)⟩
    · exact ⟨some (E.idx x), D.mem_some.2 ⟨E.idx_mem x, hx⟩⟩
  g := D.g
  g_ne := D.g_ne
  g_hol a b := by
    intro z hz
    have hz' : z ∈ (D.chart a).target ∧ (D.chart a).symm z ∈ (D.chart b).source := by
      simpa only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        mem_inter_iff, mem_preimage] using hz
    have hx := (D.chart a).map_target hz'.1
    have h1 := D.g_an (D.chart_hol a) hx hx hz'.2
    rw [(D.chart a).right_inv hz'.1] at h1
    exact h1.differentiableAt.differentiableWithinAt
  cocycle := D.cocycle

/-- The inclusion of `𝓛(-p)` into `𝓛`. -/
def incl : Incl D.line E where
  G := D.G
  hol i _ _ hi ha := D.G_an (E.chart_hol i) hi hi ha
  left i j a x hi hj ha := by
    match a, ha with
    | some k, ha => exact (E.cocycle i j k x ⟨⟨hi, hj⟩, (D.mem_some.1 ha).1⟩).symm
    | none, ha =>
      have h1 := E.cocycle i j D.i₀ x ⟨⟨hi, hj⟩, D.sub' (D.mem_none.1 ha)⟩
      change E.g i D.i₀ x * D.m x = E.g i j x * (E.g j D.i₀ x * D.m x)
      rw [← h1, mul_assoc]
  right _ _ _ _ hi ha hb := D.G_right hi ha hb

/-! ### The metric -/

/-- The weight `wt` is `t |m|²` on the disc, smooth, and positive away from `p`. -/
structure Good (wt : X → ℝ) (t : ℝ) : Prop where
  smooth : SmoothFun wt
  pos : ∀ x, x ≠ p → 0 < wt x
  t_pos : 0 < t
  eq : ∀ x ∈ D.V, wt x = t * ‖D.m x‖ ^ 2

/-- The squared lengths of the frames. -/
def wfun (w : E.HermWeight) (wt : X → ℝ) (t : ℝ) : Option E.ι → X → ℝ
  | some i, x => w.w i x / wt x
  | none, x => w.w D.i₀ x / t

/-- The squared length of a frame is smooth in every holomorphic chart. -/
lemma _root_.LaughlinSurface.PointLine.w_contDiffAt {X : Type} [TopologicalSpace X]
    [ChartedSpace ℂ X] {E : HolLine X} (w : E.HermWeight) {d : OpenPartialHomeomorph X ℂ}
    (hd : HolChart d) {x : X} (hx : x ∈ d.source) {i : E.ι} (hi : x ∈ (E.chart i).source) :
    ContDiffAt ℝ ∞ (fun z => w.w i (d.symm z)) (d x) := by
  have h1 := ((trans_analyticAt hd (E.chart_hol i) hx hi).contDiffAt (n := ∞)).restrict_scalars ℝ
  have h2 : ContDiffAt ℝ ∞ (fun ζ => w.w i ((E.chart i).symm ζ)) (E.chart i (d.symm (d x))) := by
    rw [d.left_inv hx]
    exact (w.smooth i).contDiffAt ((E.chart i).open_target.mem_nhds ((E.chart i).map_source hi))
  refine (ContDiffAt.comp (g := fun ζ => w.w i ((E.chart i).symm ζ))
    (f := fun ζ => E.chart i (d.symm ζ)) _ h2 h1).congr_of_eventuallyEq ?_
  filter_upwards [ev_trans (c' := E.chart i) hx hi] with ζ hζ
  simp only [Function.comp_apply, hζ.2]

variable {D} {wt : X → ℝ} {t : ℝ}

/-- The metric `w / wt` on `𝓛(-p)`. -/
def weight (w : E.HermWeight) (h : D.Good wt t) : D.line.HermWeight where
  w := D.wfun w wt t
  pos a x hx := by
    match a, hx with
    | some i, hx =>
      exact div_pos (w.pos i x (D.mem_some.1 hx).1) (h.pos x (D.mem_some.1 hx).2)
    | none, hx => exact div_pos (w.pos _ x (D.sub' (D.mem_none.1 hx))) h.t_pos
  smooth a := by
    intro z hz
    have hz' : z ∈ (D.chart a).target := hz
    have hx := (D.chart a).map_target hz'
    refine ContDiffAt.contDiffWithinAt ?_
    change ContDiffAt ℝ ∞ (fun ζ => D.wfun w wt t a ((D.chart a).symm ζ)) z
    have hr := (D.chart a).right_inv hz'
    match a, hz', hx, hr with
    | some i, hz', hx, hr =>
      have h1 := w_contDiffAt w (D.chart_hol _) hx (D.mem_some.1 hx).1
      rw [hr] at h1
      exact h1.div (h.smooth.contDiffAt (D.chart_hol _) hz') (h.pos _ (D.mem_some.1 hx).2).ne'
    | none, hz', hx, hr =>
      have h1 := w_contDiffAt w (D.chart_hol _) hx (D.sub' (D.mem_none.1 hx))
      rw [hr] at h1
      exact h1.div_const t
  change a b x hx := by
    obtain ⟨ha, hb⟩ : x ∈ (D.chart a).source ∩ (D.chart b).source := hx
    change D.wfun w wt t b x = D.wfun w wt t a x * ‖D.g a b x‖ ^ 2
    have ht := h.t_pos.ne'
    match a, b, ha, hb with
    | some i, some j, ha, hb =>
      change w.w j x / wt x = w.w i x / wt x * ‖E.g i j x‖ ^ 2
      rw [w.change i j x ⟨(D.mem_some.1 ha).1, (D.mem_some.1 hb).1⟩]
      ring
    | some i, none, ha, hb =>
      have hV := D.mem_none.1 hb
      have hm := norm_ne_zero_iff.2 (D.m_ne (D.sub hV) (D.mem_some.1 ha).2)
      change w.w D.i₀ x / t = w.w i x / wt x * ‖E.g i D.i₀ x * D.m x‖ ^ 2
      rw [w.change i D.i₀ x ⟨(D.mem_some.1 ha).1, D.sub' hV⟩, h.eq x hV, norm_mul]
      field_simp
    | none, some j, ha, hb =>
      have hV := D.mem_none.1 ha
      have hm := norm_ne_zero_iff.2 (D.m_ne (D.sub hV) (D.mem_some.1 hb).2)
      change w.w j x / wt x = w.w D.i₀ x / t * ‖E.g D.i₀ j x * (D.m x)⁻¹‖ ^ 2
      rw [w.change D.i₀ j x ⟨D.sub' hV, (D.mem_some.1 hb).1⟩, h.eq x hV, norm_mul, norm_inv]
      field_simp
    | none, none, ha, hb =>
      change w.w D.i₀ x / t = w.w D.i₀ x / t * ‖(1 : ℂ)‖ ^ 2
      simp

/-- The inclusion multiplies squared lengths by `wt`. -/
lemma scales (w : E.HermWeight) (h : D.Good wt t) : D.incl.Scales w (weight w h) wt := by
  intro i a x hi ha
  have ha' : x ∈ (D.chart a).source := ha
  change w.w i x * ‖D.G i a x‖ ^ 2 = wt x * D.wfun w wt t a x
  have ht := h.t_pos.ne'
  match a, ha' with
  | some k, ha =>
    have h1 := (h.pos x (D.mem_some.1 ha).2).ne'
    change w.w i x * ‖E.g i k x‖ ^ 2 = wt x * (w.w k x / wt x)
    rw [w.change i k x ⟨hi, (D.mem_some.1 ha).1⟩]
    field_simp
  | none, ha =>
    have hV := D.mem_none.1 ha
    change w.w i x * ‖E.g i D.i₀ x * D.m x‖ ^ 2 = wt x * (w.w D.i₀ x / t)
    rw [w.change i D.i₀ x ⟨hi, D.sub' hV⟩, h.eq x hV, norm_mul]
    field_simp

/-! ### Orders and the range of the inclusion -/

variable (D)

omit [T2Space X] in
lemma m_order {i : E.ι} (hi : p ∈ (E.chart i).source) :
    analyticOrderAt (fun z => D.m ((E.chart i).symm z)) (E.chart i p) = 1 := by
  have hp := D.sub D.mem
  refine AnalyticAt.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    (D.m_analyticAt (E.chart_hol i) hi hp) ?_ ?_
  · simp only [m, (E.chart i).left_inv hi, sub_self]
  · change deriv (fun z => D.c ((E.chart i).symm z) - D.c p) (E.chart i p) ≠ 0
    rw [deriv_sub_const]
    exact deriv_trans_ne_zero (E.chart_hol i) D.hc hi hp

omit [T2Space X] in
lemma g_order (E : HolLine X) {i j : E.ι} {q : X} (hi : q ∈ (E.chart i).source)
    (hj : q ∈ (E.chart j).source) :
    analyticOrderAt (fun z => E.g i j ((E.chart i).symm z)) (E.chart i q) = 0 := by
  refine (g_analyticAt E (E.chart_hol i) hi hi hj).analyticOrderAt_eq_zero.2 ?_
  rw [(E.chart i).left_inv hi]
  exact E.g_ne i j q ⟨hi, hj⟩

/-- The order grows by one at `p` and does not change elsewhere. -/
lemma incl_ord {s : D.line.ι → X → ℂ} (hs : D.line.IsHol s) (q : X) :
    E.ordAt (D.incl.app s) q = D.line.ordAt s q + ((Finsupp.single p 1 : X →₀ ℕ) q : ℕ∞) := by
  classical
  have hi := E.idx_mem q
  by_cases hq : q = p
  · subst hq
    have ha : q ∈ (D.line.chart none).source := D.mem_none.2 D.mem
    rw [Incl.app_ord hs hi ha, Finsupp.single_eq_same, Nat.cast_one]
    congr 1
    have h1 : (fun z => D.incl.G (E.idx q) none ((E.chart (E.idx q)).symm z)) =
        (fun z => E.g (E.idx q) D.i₀ ((E.chart (E.idx q)).symm z)) *
          fun z => D.m ((E.chart (E.idx q)).symm z) := rfl
    have h0 := D.sub' D.mem
    rw [h1, analyticOrderAt_mul (g_analyticAt E (E.chart_hol _) hi hi h0)
      (D.m_analyticAt (E.chart_hol _) hi (D.sub D.mem)), g_order E hi h0, D.m_order hi, zero_add]
  · have ha : q ∈ (D.line.chart (some (E.idx q))).source := D.mem_some.2 ⟨hi, hq⟩
    rw [Incl.app_ord hs hi ha, Finsupp.single_eq_of_ne hq, Nat.cast_zero]
    congr 1
    exact g_order E hi hi

open Classical in
/-- A section of `𝓛` that vanishes at `p`, as a section of `𝓛(-p)`. -/
def quot (s : E.ι → X → ℂ) : Option E.ι → X → ℂ
  | some i, x => if x ∈ (D.chart (some i)).source then s i x else 0
  | none, x => if x ∈ D.V then dslope (fun z => s D.i₀ (D.c.symm z)) (D.c p) (D.c x) else 0

variable {D} {s : E.ι → X → ℂ}

omit [T2Space X] in
lemma quot_some {i : E.ι} {x : X} (hx : x ∈ (D.chart (some i)).source) :
    D.quot s (some i) x = s i x := ite_eq_left hx

omit [T2Space X] in
lemma quot_none {x : X} (hx : x ∈ D.V) :
    D.quot s none x = dslope (fun z => s D.i₀ (D.c.symm z)) (D.c p) (D.c x) := ite_eq_left hx

omit [T2Space X] in
lemma m_mul_quot (h0 : s D.i₀ p = 0) {x : X} (hx : x ∈ D.V) :
    D.m x * D.quot s none x = s D.i₀ x := by
  have h1 := sub_smul_dslope (fun z => s D.i₀ (D.c.symm z)) (D.c p) (D.c x)
  simp only [D.c.left_inv (D.sub hx), D.c.left_inv (D.sub D.mem), h0, sub_zero, smul_eq_mul] at h1
  rw [quot_none hx]
  exact h1

lemma quot_hol (hs : E.IsHol s) (h0 : s D.i₀ p = 0) : D.line.IsHol (D.quot s) := by
  refine isHol_of (fun a x hx => ?_) (fun a b x hx => ?_) fun a x hx => ?_
  · have hx' : x ∈ (D.chart a).source := hx
    have hev : ∀ᶠ z in 𝓝 (D.chart a x), z ∈ (D.chart a).target :=
      (D.chart a).open_target.mem_nhds ((D.chart a).map_source hx')
    change AnalyticAt ℂ (fun z => D.quot s a ((D.chart a).symm z)) (D.chart a x)
    match a, hx', hev with
    | some i, hx, hev =>
      refine (comp_analyticAt' hs (D.chart_hol (some i)) hx (D.mem_some.1 hx).1).congr ?_
      filter_upwards [hev] with z hz
      exact (quot_some ((D.chart (some i)).map_target hz)).symm
    | none, hx, hev =>
      have hpn : p ∈ (D.chart none).source := D.mem_none.2 D.mem
      have hd : DifferentiableOn ℂ (fun z => s D.i₀ ((D.chart none).symm z))
          (D.chart none).target := by
        intro z hz
        have hy := (D.chart none).map_target hz
        have h1 := comp_analyticAt' hs (D.chart_hol none) hy (D.sub' (D.mem_none.1 hy))
        rw [(D.chart none).right_inv hz] at h1
        exact h1.differentiableAt.differentiableWithinAt
      have h2 := ((Complex.differentiableOn_dslope
        ((D.chart none).open_target.mem_nhds ((D.chart none).map_source hpn))).2 hd).analyticAt hev
      refine h2.congr ?_
      filter_upwards [hev] with z hz
      have hy := D.mem_none.1 ((D.chart none).map_target hz)
      rw [quot_none hy]
      change _ = dslope (fun z => s D.i₀ (D.c.symm z)) (D.c p)
        (D.chart none ((D.chart none).symm z))
      rw [(D.chart none).right_inv hz]
      rfl
  · obtain ⟨ha, hb⟩ : x ∈ (D.chart a).source ∩ (D.chart b).source := hx
    change D.quot s a x = D.g a b x * D.quot s b x
    match a, b, ha, hb with
    | some i, some j, ha, hb =>
      rw [quot_some ha, quot_some hb]
      exact hs.1.change i j x ⟨(D.mem_some.1 ha).1, (D.mem_some.1 hb).1⟩
    | some i, none, ha, hb =>
      have hV := D.mem_none.1 hb
      change _ = E.g i D.i₀ x * D.m x * _
      rw [quot_some ha, mul_assoc, m_mul_quot h0 hV]
      exact hs.1.change i D.i₀ x ⟨(D.mem_some.1 ha).1, D.sub' hV⟩
    | none, some j, ha, hb =>
      have hV := D.mem_none.1 ha
      have hm := D.m_ne (D.sub hV) (D.mem_some.1 hb).2
      refine mul_left_cancel₀ hm ?_
      change _ = D.m x * (E.g D.i₀ j x * (D.m x)⁻¹ * _)
      rw [quot_some hb, m_mul_quot h0 hV,
        hs.1.change D.i₀ j x ⟨D.sub' hV, (D.mem_some.1 hb).1⟩]
      field_simp
    | none, none, ha, hb => exact (one_mul _).symm
  · have hx' : x ∉ (D.chart a).source := hx
    match a, hx' with
    | some i, hx => exact ite_eq_right hx
    | none, hx => exact ite_eq_right fun h => hx (D.mem_none.2 h)

lemma app_quot (hs : E.IsHol s) (h0 : s D.i₀ p = 0) : D.incl.app (D.quot s) = s := by
  funext i x
  by_cases hi : x ∈ (E.chart i).source
  swap
  · exact (D.incl.app_of_notMem (D.quot s) hi).trans (hs.1.zero i x hi).symm
  have ha : x ∈ (D.chart (D.line.idx x)).source := D.line.idx_mem x
  refine (D.incl.app_idx (D.quot s) hi).trans ?_
  change D.G i (D.line.idx x) x * D.quot s (D.line.idx x) x = s i x
  generalize D.line.idx x = a at ha
  match a, ha with
  | some k, ha =>
    rw [quot_some ha]
    exact (hs.1.change i k x ⟨hi, (D.mem_some.1 ha).1⟩).symm
  | none, ha =>
    have hV := D.mem_none.1 ha
    change E.g i D.i₀ x * D.m x * _ = _
    rw [mul_assoc, m_mul_quot h0 hV]
    exact (hs.1.change i D.i₀ x ⟨hi, D.sub' hV⟩).symm

variable (D)

/-- The image of the inclusion consists of the sections that vanish at `p`. -/
lemma range_incl : LinearMap.range D.incl.map = E.vanish (Finsupp.single p 1) := by
  classical
  ext s
  constructor
  · rintro ⟨r, rfl⟩ q
    change _ ≤ E.ordAt (D.incl.app r.val) q
    rw [D.incl_ord (val_hol r) q]
    exact le_add_self
  · intro hs
    have h1 : ((Finsupp.single p 1 : X →₀ ℕ) p : ℕ∞) ≤ E.ordAt s.val p := hs p
    have hp0 := D.sub' D.mem
    rw [Finsupp.single_eq_same, Nat.cast_one, HolLine.ordAt_eq (val_hol s) hp0] at h1
    have h0 : s.val D.i₀ p = 0 := by
      have h2 := apply_eq_zero_of_analyticOrderAt_ne_zero (Order.one_le_iff_ne_zero.1 h1)
      rwa [(E.chart D.i₀).left_inv hp0] at h2
    exact ⟨⟨D.quot s.val, quot_hol (val_hol s) h0⟩, val_ext (app_quot (val_hol s) h0)⟩

/-! ### The curvature -/

omit [T2Space X] in
/-- The density does not change under restriction of the chart. -/
lemma dens_restr (H : SurfMetric X) {d : OpenPartialHomeomorph X ℂ} (hd : HolChart d) {U : Set X}
    (hU : IsOpen U) {z : ℂ} (hz : z ∈ (d.restr U).target) : H.dens (d.restr U) z = H.dens d z := by
  have hx := (d.restr U).map_target hz
  have hx' : d.symm z ∈ d.source := by
    rw [OpenPartialHomeomorph.restr_source' _ _ hU] at hx
    exact hx.1
  have h1 := H.change _ _ (holChart_restr hd hU) hd _ ⟨hx, hx'⟩
  have h2 : deriv (fun ζ => d ((d.restr U).symm ζ)) ((d.restr U) ((d.restr U).symm z)) = 1 :=
    deriv_trans_self hx'
  have h3 : d ((d.restr U).symm z) = z := (d.restr U).right_inv hz
  rw [h2, h3, (d.restr U).right_inv hz] at h1
  simpa using h1

variable {D}

lemma weight_curvIn {w : E.HermWeight} (h : D.Good wt t) {H : SurfMetric X} {a b ε : ℝ}
    (hw : w.CurvIn H a b) (hε0 : 0 ≤ ε)
    (hε : ∀ c', HolChart c' → ∀ z ∈ c'.target, c'.symm z ≠ p →
      |(1 / 2) * Δ (fun ζ => Real.log (wt (c'.symm ζ))) z| ≤ ε * H.dens c' z) :
    (weight w h).CurvIn H (a - ε) (b + ε) := by
  intro k z hz
  have hz' : z ∈ (D.chart k).target := hz
  have hx := (D.chart k).map_target hz'
  change (a - ε) * H.dens (D.chart k) z ≤
      (1 / 2) * Δ (fun ζ => -Real.log (D.wfun w wt t k ((D.chart k).symm ζ))) z ∧
    (1 / 2) * Δ (fun ζ => -Real.log (D.wfun w wt t k ((D.chart k).symm ζ))) z ≤
      (b + ε) * H.dens (D.chart k) z
  have hev : ∀ᶠ ζ in 𝓝 z, ζ ∈ (D.chart k).target := (D.chart k).open_target.mem_nhds hz'
  have hd := H.pos _ (D.chart_hol k) z hz'
  match k, hz', hx, hev, hd with
  | some i, hz', hx, hev, hd =>
    obtain ⟨hi, hxp⟩ := D.mem_some.1 hx
    have h2 := HolLine.contDiffAt_log_w w (D.chart_hol (some i)) hz' hi
    have h3 : ContDiffAt ℝ 2 (fun ζ => Real.log (wt ((D.chart (some i)).symm ζ))) z :=
      ((h.smooth.contDiffAt (D.chart_hol _) hz').log (h.pos _ hxp).ne').of_le (by simp)
    have h4 : (fun ζ => -Real.log (D.wfun w wt t (some i) ((D.chart (some i)).symm ζ))) =ᶠ[𝓝 z]
        (fun ζ => -Real.log (w.w i ((D.chart (some i)).symm ζ))) +
          fun ζ => Real.log (wt ((D.chart (some i)).symm ζ)) := by
      filter_upwards [hev] with ζ hζ
      obtain ⟨hi', hxp'⟩ := D.mem_some.1 ((D.chart (some i)).map_target hζ)
      change -Real.log (w.w i _ / wt _) = -Real.log _ + Real.log _
      rw [Real.log_div (w.pos i _ hi').ne' (h.pos _ hxp').ne']
      ring
    rw [(InnerProductSpace.laplacian_congr_nhds h4).eq_of_nhds,
      (h2.1.of_le (by simp)).laplacian_add h3, mul_add]
    have h5 := abs_le.1 (hε _ (D.chart_hol (some i)) z hz' hxp)
    have h6 := HolLine.curvC_bounds hw (D.chart_hol (some i)) hz'
    rw [HolLine.curvC_eq w (D.chart_hol (some i)) hz' hi] at h6
    constructor <;> linarith [h6.1, h6.2, h5.1, h5.2]
  | none, hz', hx, hev, hd =>
    have hV := D.mem_none.1 hx
    have hi := D.sub' hV
    have h2 := HolLine.contDiffAt_log_w w (D.chart_hol none) hz' hi
    have h4 : (fun ζ => -Real.log (D.wfun w wt t none ((D.chart none).symm ζ))) =ᶠ[𝓝 z]
        (fun ζ => -Real.log (w.w D.i₀ ((D.chart none).symm ζ))) + fun _ => Real.log t := by
      filter_upwards [hev] with ζ hζ
      have hV' := D.mem_none.1 ((D.chart none).map_target hζ)
      change -Real.log (w.w D.i₀ _ / t) = -Real.log _ + Real.log _
      rw [Real.log_div (w.pos _ _ (D.sub' hV')).ne' h.t_pos.ne']
      ring
    have h0 : Δ (fun _ : ℂ => Real.log t) z = 0 := by
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
      simp [iteratedFDeriv_two_apply]
    rw [(InnerProductSpace.laplacian_congr_nhds h4).eq_of_nhds,
      (h2.1.of_le (by simp)).laplacian_add contDiffAt_const, h0, add_zero]
    have h6 := HolLine.curvC_bounds hw (D.chart_hol none) hz'
    rw [HolLine.curvC_eq w (D.chart_hol none) hz' hi] at h6
    have h7 := mul_nonneg hε0 hd.le
    constructor <;> linarith [h6.1, h6.2]

end Disc

end PointLine

/-- **The line `𝓛(-p)` with the metric `w / wt`.** -/
theorem exists_reduced_of_weight {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {E : HolLine X} (w : E.HermWeight) (H : SurfMetric X) {p : X}
    {c : OpenPartialHomeomorph X ℂ} {wt : X → ℝ} (hwt : IsPointWeight p c wt) (h1 : ∀ x, wt x ≤ 1)
    {a b ε : ℝ} (hw : w.CurvIn H a b)
    (hε : ∀ c', HolChart c' → ∀ z ∈ c'.target, c'.symm z ≠ p →
      |(1 / 2) * Δ (fun ζ => Real.log (wt (c'.symm ζ))) z| ≤ ε * H.dens c' z) :
    ∃ Q : HolLine.Reduced w H (Finsupp.single p 1), Q.wt = wt ∧ Q.w'.CurvIn H (a - ε) (b + ε) := by
  obtain ⟨r, t, hr, ht, hball, heq⟩ := hwt.near
  have hi₀ := E.idx_mem p
  set V : Set X := (c.source ∩ c ⁻¹' Metric.ball (c p) r) ∩ (E.chart (E.idx p)).source with hV
  let D : PointLine.Disc E p :=
    { c := c
      hc := hwt.chart
      i₀ := E.idx p
      V := V
      isOpen := (c.isOpen_inter_preimage Metric.isOpen_ball).inter (E.chart _).open_source
      mem := ⟨⟨hwt.mem, Metric.mem_ball_self hr⟩, hi₀⟩
      sub := fun x hx => hx.1.1
      sub' := fun x hx => hx.2 }
  have hg : D.Good wt t :=
    { smooth := hwt.smooth
      pos := hwt.pos
      t_pos := ht
      eq := fun x hx => by
        have h2 := heq (c x) hx.1.2
        rwa [c.left_inv hx.1.1] at h2 }
  -- the error is not negative, because the surface has points other than `p` near `p`
  have hε0 : 0 ≤ ε := by
    have hz : c p + (r / 2 : ℝ) ∈ Metric.ball (c p) r := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    have hzt := hball hz
    have hne : c.symm (c p + (r / 2 : ℝ)) ≠ p := by
      intro h2
      have h3 := c.right_inv hzt
      rw [h2] at h3
      have h4 : ((r / 2 : ℝ) : ℂ) = 0 := by simpa using h3
      exact (half_pos hr).ne' (ofReal_eq_zero.1 h4)
    have h2 := (abs_nonneg _).trans (hε c hwt.chart _ hzt hne)
    exact nonneg_of_mul_nonneg_left h2 (H.pos c hwt.chart _ hzt)
  have hsc := PointLine.Disc.scales w hg
  refine ⟨{ E' := D.line
            w' := PointLine.Disc.weight w hg
            wt := wt
            wt_cont := hwt.smooth.continuous
            wt_nonneg := fun x => ?_
            wt_le_one := h1
            j := D.incl.map
            J := D.incl.sqK.map
            j_nsq := fun s x => hsc.nsq s.val x
            J_nsq := fun v x => (hsc.sqK H).nsq v.val x
            j_range := D.range_incl
            j_ord := fun s q => D.incl_ord (PointLine.val_hol s) q
            pair := fun s s' v hv => ?_ }, rfl, PointLine.Disc.weight_curvIn hg hw hε0 hε⟩
  · by_cases hx : x = p
    · rw [hx, hg.eq p D.mem]; positivity
    · exact (hwt.pos x hx).le
  · change D.incl.sqK.app v.val = _
    rw [hv]
    exact PointLine.Incl.app_wronskian (PointLine.val_hol s) (PointLine.val_hol s')

end LaughlinSurface
