-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.Stretch
public import LaughlinBerry.FlatStart
public import LaughlinBerry.Response
public import LaughlinBerry.Gauge

@[expose] public section

/-!
# The curvature is a scalar in genus one

If the curvature of one line is close to the scalar `-(1/3) ∫ b ∧ b'`, protection holds for this line, and
then the curvature is even closer to the scalar. So on the path from the flat metric to a given metric the
curvature can never leave a small neighbourhood of the scalar.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex LaughlinSurface

noncomputable section

namespace LaughlinBerry

variable {R : RefSurface} {A : ℝ}

/-- **Self-improvement**: there is an `ε₀` such that the bound `ε₀` implies every other bound at large `L`. -/
theorem near_improves (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (k : ℕ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → Eventually R A k fun M N F _ _ _ W _ D =>
      M.Near W N D ε₀ → M.Near W N D ε := by
  obtain ⟨ε₀, h0, hp⟩ := protection_of_near F2 KZ R A k
  refine ⟨ε₀, h0, fun ε hε => ?_⟩
  have hprot : ProtectedOn R A k fun M N F _ _ _ W _ D => M.Near W N D ε₀ :=
    fun χ hχ hd K hK hKχ m => hp χ hχ hd K hK hKχ m
  choose C hC using fun l l' => response_flux_on F2 KZ R A k _ hprot (R.basis.e l) (R.basis.e l') 1
  choose L₀ hL using hC
  refine ⟨1 + ∑ l, ∑ l', (|L₀ l l'| + |C l l'| / ε), fun M hM N hN F _ _ _ W a₀ D hD hnear a l l' => ?_⟩
  have hs : |L₀ l l'| + |C l l'| / ε ≤ ∑ l, ∑ l', (|L₀ l l'| + |C l l'| / ε) :=
    (Finset.single_le_sum (f := fun l' => |L₀ l l'| + |C l l'| / ε) (fun _ _ => by positivity)
      (Finset.mem_univ l')).trans
      (Finset.single_le_sum (f := fun l => ∑ l', (|L₀ l l'| + |C l l'| / ε))
        (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ l))
  have h1 : 0 ≤ |C l l'| / ε := by positivity
  have h2 : L₀ l l' ≤ M.L := by linarith [le_abs_self (L₀ l l')]
  have h3 : |C l l'| / ε ≤ M.L := by linarith [abs_nonneg (L₀ l l')]
  refine (hL l l' M h2 N hN F W a D hD hnear).trans ?_
  rw [pow_one, div_le_iff₀ M.L_pos]
  have h4 := (div_le_iff₀ hε).1 h3
  linarith [le_abs_self (C l l')]

/-- It is enough to know the bound on one period cell of the fluxes. -/
theorem near_of_cell {M : MagLine R A} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (W : FockRep M.Space F) (N : ℕ) (D : R.X →₀ ℕ) {ε : ℝ} (a₀ : closedForms R.X)
    (h : ∀ t : Fin R.g ⊕ Fin R.g → ℝ, (∀ l, t l ∈ Icc (0 : ℝ) 1) → ∀ l l',
      ‖M.chernAt W N (a₀ + ∑ i, t i • R.basis.e i) D (R.basis.e l) (R.basis.e l') +
        ((1 / 3 * pairing R.h R.area (R.basis.e l) (R.basis.e l') : ℝ) : ℂ) •
          M.P W (a₀ + ∑ i, t i • R.basis.e i) D N‖ ≤ ε) : M.Near W N D ε := by
  intro a l l'
  obtain ⟨t, f, hf⟩ := R.basis.span (a - a₀)
  set c := a - a₀ - ∑ l, t l • R.basis.e l with hc
  have hG := (IsGauge.sum Finset.univ fun i _ => (R.basis.gauge i).int ⌊t i⌋).add hf.gauge
  have ha : a = (a₀ + ∑ i, Int.fract (t i) • R.basis.e i) +
      (∑ i, ((⌊t i⌋ : ℤ) : ℝ) • R.basis.e i + c) := by
    have h1 : ∑ i, t i • R.basis.e i =
        ∑ i, Int.fract (t i) • R.basis.e i + ∑ i, ((⌊t i⌋ : ℤ) : ℝ) • R.basis.e i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← add_smul, Int.fract_add_floor]
    rw [hc, h1]
    abel
  rw [ha, norm_chernAt_gauge W hG]
  exact h _ (fun i => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩) l l'

/-- The Fock representations of equal lines. -/
theorem exists_transport {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]
    {M₁ M₂ : LineData X} (h : M₁ = M₂) {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (W : FockRep M₂.Space F) : ∃ W₁ : FockRep M₁.Space F,
      (∀ a D N, M₁.P W₁ a D N = M₂.P W a D N) ∧
        ∀ N a D b b', M₁.chernAt W₁ N a D b b' = M₂.chernAt W N a D b b' := by
  subst h
  exact ⟨W, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

/-- **The path**: a bound that holds at the beginning of a path of metrics and improves itself holds at the
end. -/
theorem near_of_path (p : MetricPath R A) {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (W' : ∀ s, FockRep (p.line s).Space F) (N : ℕ) (D : R.X →₀ ℕ) {ε : ℝ} (hε : 0 < ε)
    (hc : ∀ l l', Continuous fun q : unitInterval × (Fin R.g ⊕ Fin R.g → ℝ) =>
      (p.line q.1).chernAt (W' q.1) N (0 + ∑ i, q.2 i • R.basis.e i) D (R.basis.e l) (R.basis.e l') +
        ((1 / 3 * pairing R.h R.area (R.basis.e l) (R.basis.e l') : ℝ) : ℂ) •
          (p.line q.1).P (W' q.1) (0 + ∑ i, q.2 i • R.basis.e i) D N)
    (h0 : (p.line 0).Near (W' 0) N D ε)
    (hi : ∀ s, (p.line s).Near (W' s) N D ε → (p.line s).Near (W' s) N D (ε / 2)) :
    (p.line 1).Near (W' 1) N D ε := by
  set K : Set (Fin R.g ⊕ Fin R.g → ℝ) := univ.pi fun _ => Icc 0 1 with hK
  have hKc : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hcell : ∀ (s : unitInterval) (δ : ℝ), (∀ t ∈ K, ∀ l l',
      ‖(p.line s).chernAt (W' s) N (0 + ∑ i, t i • R.basis.e i) D (R.basis.e l) (R.basis.e l') +
        ((1 / 3 * pairing R.h R.area (R.basis.e l) (R.basis.e l') : ℝ) : ℂ) •
          (p.line s).P (W' s) (0 + ∑ i, t i • R.basis.e i) D N‖ ≤ δ) → (p.line s).Near (W' s) N D δ :=
    fun s δ h => near_of_cell (W' s) N D 0 fun t ht l l' => h t (fun i _ => ht i) l l'
  let S : Set unitInterval := {s | (p.line s).Near (W' s) N D ε}
  have hclosed : IsClosed S := by
    have h1 : S = ⋂ t ∈ K, ⋂ l, ⋂ l', {s : unitInterval |
        ‖(p.line s).chernAt (W' s) N (0 + ∑ i, t i • R.basis.e i) D (R.basis.e l) (R.basis.e l') +
          ((1 / 3 * pairing R.h R.area (R.basis.e l) (R.basis.e l') : ℝ) : ℂ) •
            (p.line s).P (W' s) (0 + ∑ i, t i • R.basis.e i) D N‖ ≤ ε} := by
      ext s
      simp only [mem_iInter, mem_setOf_eq, S]
      exact ⟨fun h t _ l l' => h _ l l', fun h => hcell s ε fun t ht l l' => h t ht l l'⟩
    rw [h1]
    refine isClosed_biInter fun t _ => isClosed_iInter fun l => isClosed_iInter fun l' => ?_
    exact isClosed_le ((hc l l').comp (continuous_id.prodMk continuous_const)).norm continuous_const
  have hopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    have h2 := hi s hs
    have h3 : ∀ᶠ s' in 𝓝 s, ∀ t ∈ K, ∀ l l',
        ‖(p.line s').chernAt (W' s') N (0 + ∑ i, t i • R.basis.e i) D (R.basis.e l) (R.basis.e l') +
          ((1 / 3 * pairing R.h R.area (R.basis.e l) (R.basis.e l') : ℝ) : ℂ) •
            (p.line s').P (W' s') (0 + ∑ i, t i • R.basis.e i) D N‖ < ε := by
      refine hKc.eventually_forall_of_forall_eventually fun t _ => ?_
      rw [Filter.eventually_all]
      intro l
      rw [Filter.eventually_all]
      intro l'
      refine (hc l l').norm.continuousAt.eventually_lt continuousAt_const ?_
      exact (h2 _ l l').trans_lt (half_lt_self hε)
    filter_upwards [h3] with s' hs'
    exact hcell s' ε fun t ht l l' => (hs' t ht l l').le
  have huniv : S = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, h0⟩
  have : (1 : unitInterval) ∈ S := huniv ▸ mem_univ _
  exact this

/-- **Genus one.** -/
theorem flux_scalar_torus (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (TU : TorusUniformization)
    (R : RefSurface) (A : ℝ) (k : ℕ) (hg : R.g = 1) : FluxScalar R A k := by
  intro b b' ε hε
  let i₀ : Fin R.g := ⟨0, by omega⟩
  obtain ⟨T⟩ := exists_flatTorus TU R hg
  obtain ⟨A₁, hpath⟩ := exists_path T A
  obtain ⟨ε₀, h0, himp⟩ := near_improves F2 KZ R A₁ k
  set x := pairing R.h R.area b b' with hx
  have hx0 : 0 < 2 * (|x| + 1) := by positivity
  obtain ⟨L₁, h₁⟩ := himp (ε₀ / 2) (half_pos h0)
  obtain ⟨L₂, h₂⟩ := himp (ε / (2 * (|x| + 1))) (by positivity)
  obtain ⟨L₃, h₃⟩ := near_flat F2 KZ R hg T A₁ k h0
  obtain ⟨L₄, h₄⟩ := chernAt_one_matrix F2 R A k (rankStatement KZ R A k) i₀ b b' (half_pos hε)
  refine ⟨max (max L₁ L₂) (max (max L₃ L₄) (k + 4)), fun M hM N hN F _ _ _ W a D hD => ?_⟩
  have m₁ := ((le_max_left _ _).trans (le_max_left _ _)).trans hM
  have m₂ := ((le_max_right _ _).trans (le_max_left _ _)).trans hM
  have m₃ := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hM
  have m₄ := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hM
  have m₅ := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  -- the number of electrons is large
  have hNlarge : 2 * (R.g : ℤ) - 1 < N := by
    have h5 : M.L ^ 2 = 3 * ((N : ℝ) + R.g - 1) + k := hN
    have h6 : ((k : ℝ) + 4) ^ 2 ≤ M.L ^ 2 := by
      have : (0 : ℝ) ≤ k := k.cast_nonneg
      gcongr
    rw [h5, hg] at h6
    have h7 : (1 : ℝ) < N := by
      push_cast at h6
      nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    have h8 : 1 < N := by exact_mod_cast h7
    rw [hg]
    push_cast
    omega
  obtain ⟨p, hpL, hp1, hp0⟩ := hpath M
  obtain ⟨W₁, hW₁, hW₁'⟩ := exists_transport hp1 W
  have hfill : ∀ s, (p.line s).Filled N k := fun s => by
    change p.L ^ 2 = _
    rw [hpL]
    exact hN
  have hLs : ∀ s, (p.line s).L = M.L := fun s => hpL
  obtain ⟨W', hW', hcont⟩ := p.exists_reps 1 W₁
  -- smooth in the flux at the end of the path
  let e := (finSumFinEquiv (m := R.g) (n := R.g)).symm
  have hre : ∀ t : Fin (R.g + R.g) → ℝ, ∑ i, t i • R.basis.e (e i) =
      ∑ l, t (e.symm l) • R.basis.e l := fun t => by
    rw [← e.sum_comp fun l => t (e.symm l) • R.basis.e l]
    simp
  have hsm : ContDiff ℝ ∞ fun t : Fin (R.g + R.g) → ℝ =>
      (p.line 1).P W₁ (0 + ∑ i, t i • R.basis.e (e i)) D N := by
    have h5 := (ground_chern KZ R A₁ (p.line 1) N k hNlarge (hfill 1) W₁ 0 D hD).1
    have h6 : ContDiff ℝ ∞ fun t : Fin (R.g + R.g) → ℝ => fun l => t (e.symm l) := by fun_prop
    have h7 : (fun t : Fin (R.g + R.g) → ℝ => (p.line 1).P W₁ (0 + ∑ i, t i • R.basis.e (e i)) D N) =
        (fun c : Fin R.g ⊕ Fin R.g → ℝ => (p.line 1).P W₁ (0 + ∑ l, c l • R.basis.e l) D N) ∘
          fun t l => t (e.symm l) := by
      funext t
      simp only [Function.comp_apply, hre]
    rw [h7]
    exact h5.comp h6
  obtain ⟨c₁, c₂⟩ := hcont N 0 D (fun i => R.basis.e (e i)) hsm
  have hmap : Continuous fun q : unitInterval × (Fin R.g ⊕ Fin R.g → ℝ) =>
      (q.1, fun i : Fin (R.g + R.g) => q.2 (e i)) :=
    continuous_fst.prodMk (continuous_pi fun i => (continuous_apply (e i)).comp continuous_snd)
  have hsum : ∀ t : Fin R.g ⊕ Fin R.g → ℝ, ∑ i, t (e i) • R.basis.e (e i) = ∑ l, t l • R.basis.e l :=
    fun t => e.sum_comp fun l => t l • R.basis.e l
  have near1 : (p.line 1).Near (W' 1) N D ε₀ := by
    refine near_of_path p W' N D h0 (fun l l' => ?_) ?_ fun s hs => ?_
    · have d₁ := (c₂ (e.symm l) (e.symm l')).comp hmap
      have d₂ := c₁.comp hmap
      simp only [Function.comp_def, hsum, Equiv.apply_symm_apply] at d₁ d₂
      have d₃ : Continuous fun q : unitInterval × (Fin R.g ⊕ Fin R.g → ℝ) =>
          ((1 / 3 * pairing R.h R.area (R.basis.e l) (R.basis.e l') : ℝ) : ℂ) •
            (p.line q.1).P (W' q.1) (0 + ∑ i, q.2 i • R.basis.e i) D N := by
        fun_prop
      exact d₁.add d₃
    · exact h₃ (p.line 0) (by rw [hLs]; exact m₃) N (hfill 0) F (W' 0) 0 D hD hp0
    · exact h₁ (p.line s) (by rw [hLs]; exact m₁) N (hfill s) F (W' s) 0 D hD hs
  have near2 := h₂ (p.line 1) (by rw [hLs]; exact m₂) N (hfill 1) F (W' 1) 0 D hD near1
  rw [hW'] at near2
  have n₁ := near2 a (.inl i₀) (.inr i₀)
  rw [hW₁, hW₁', R.basis.ab, if_pos rfl, mul_one] at n₁
  have n₂ := h₄ M m₄ N hN F W a D hD
  have hsplit : M.chernAt W N a D b b' + ((1 / 3 * x : ℝ) : ℂ) • M.P W a D N =
      (M.chernAt W N a D b b' - (x : ℂ) • M.chernAt W N a D (R.basis.e (.inl i₀)) (R.basis.e (.inr i₀))) +
        (x : ℂ) • (M.chernAt W N a D (R.basis.e (.inl i₀)) (R.basis.e (.inr i₀)) +
          ((1 / 3 : ℝ) : ℂ) • M.P W a D N) := by
    rw [smul_add, smul_smul]
    push_cast
    module
  change ‖M.chernAt W N a D b b' + ((1 / 3 * x : ℝ) : ℂ) • M.P W a D N‖ ≤ ε
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have n₃ : ‖(x : ℂ) • (M.chernAt W N a D (R.basis.e (.inl i₀)) (R.basis.e (.inr i₀)) +
      ((1 / 3 : ℝ) : ℂ) • M.P W a D N)‖ ≤ ε / 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc |x| * _ ≤ (|x| + 1) * (ε / (2 * (|x| + 1))) :=
          mul_le_mul (by linarith) n₁ (norm_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp
  linarith

/-- **All genera**: the curvature tends to the scalar. -/
theorem flux_scalar (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (TU : TorusUniformization)
    (R : RefSurface) (A : ℝ) (k : ℕ) : FluxScalar R A k := by
  rcases Nat.lt_or_ge R.g 2 with h | h
  · interval_cases hg : R.g
    · exact flux_scalar_zero F2 KZ R A k hg
    · exact flux_scalar_torus F2 KZ TU R A k hg
  · exact flux_scalar_higher F2 KZ R A k h

/-- **Protection on discs**, for all genera. -/
theorem protected_all (F2 : DbarL2Estimate) (KZ : KlevtsovZvonkine) (TU : TorusUniformization)
    (R : RefSurface) (A : ℝ) (k : ℕ) : Protected R A k :=
  fun χ hχ hd K hK hKχ m => protection_of_scalar F2 KZ R A k (flux_scalar F2 KZ TU R A k) χ hχ hd K hK hKχ m

end LaughlinBerry
