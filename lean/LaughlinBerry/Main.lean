-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinBerry.Final
public import LaughlinBerry.HoloFrame
public import LaughlinBerry.CycleChern
public import LaughlinBerry.PinDegree
public import LaughlinBerry.DbarL2

@[expose] public section

/-!
# Protection, response, braiding and charge

The five results on the ground space at the filling `Q = L² = 3 (N + g - 1) + k`, where `N` is the number
of electrons and `k` the number of pins. The surface and its complex structure are fixed, the metric has
geometry bounded by `A` and is comparable with a fixed reference metric up to the factor `A`, and `L → ∞`.
An error is rapidly small if for every `m` it is at most `C / L ^ m` for all `L ≥ L₀`, with `C` and `L₀`
that depend on `m`, on `A` and on the fixed data of the statement, and not on the metric, the line, the
flux or the pins.

* `state_bundle`: the ground space as a bundle over the fluxes and the pins, its rank and Chern character.
* `protection`: a measurement in a disc acts on the ground space as a scalar.
* `response`, `flux_loops`: the curvature of the ground space, and the commutator of two flux loops.
* `braiding`, `circuit`: the transport along a braid.
* `charge`: the charge of one pin.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex LaughlinSurface

noncomputable section

namespace LaughlinBerry

variable {R : RefSurface} {A : ℝ}

/-! ### The bundle of ground states -/

/-- **The ground states as a bundle over fluxes and pins** (Proposition 6.1). At the filling
`L² = 3 (N + g - 1) + k` and for `N > 2g - 1`:

1. the ground space has dimension `3ᵍ` for all fluxes and all pins, also when pins coincide;
2. the ground projection depends smoothly on the period coordinates of the flux and on the ordered pins,
   also through collisions;
3. for fixed flux it is a holomorphic subbundle of the constant Hilbert space: near every
   configuration there is a holomorphic frame. The frame depends only on the divisor of the pins, so the
   bundle comes from the symmetric product. The connection `P d` is its Chern connection: it is
   compatible with the inner product and its `(0,1)` part is `∂̄`;
4. `ch / 3ᵍ = exp (-N ∑ⱼ ηⱼ - A*θ / 3)`, tested on all product cycles (that they generate the homology is
   not proved here);
5. the integral of `(i/2π) tr F / 3ᵍ` over the positions of one pin is `-N - g/3`;
6. over the torus of fluxes alone, the normalized Chern character is `exp (-θ / 3)`. -/
theorem state_bundle (KZ : KlevtsovZvonkine) (R : RefSurface) (A : ℝ) (k : ℕ) (M : MagLine R A) (N : ℕ)
    (hN : 2 * (R.g : ℤ) - 1 < N) (hQ : M.Filled N k)
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (W : FockRep M.Space F) (a : closedForms R.X) :
    (∀ D : R.X →₀ ℕ, D.degree = k → Module.finrank ℂ (M.ground W a D N) = 3 ^ R.g) ∧
    (∀ χ : Fin k → OpenPartialHomeomorph R.X ℂ, (∀ j, HolChart (χ j)) →
      ContDiffOn ℝ ∞ (M.basisPlot W N a χ) (univ ×ˢ univ.pi fun j => (χ j).target)) ∧
    (∀ χ : Fin k → OpenPartialHomeomorph R.X ℂ, (∀ j, HolChart (χ j)) →
      let Φ : (Fin k → ℂ) → F →L[ℂ] F := fun ζ => M.basisPlot W N a χ (0, ζ)
      (∀ ζ₀ ∈ univ.pi fun j => (χ j).target, ∃ (O : Set (Fin k → ℂ)) (s : Fin (3 ^ R.g) → (Fin k → ℂ) → F),
        IsOpen O ∧ ζ₀ ∈ O ∧ (∀ i, DifferentiableOn ℂ (s i) O) ∧
        (∀ ζ ∈ O, LinearIndependent ℂ (fun i => s i ζ) ∧ ∀ i, Φ ζ (s i ζ) = s i ζ) ∧
        ∀ ζ ∈ O, ∀ ζ' ∈ O, divisor (fun j => (χ j).symm (ζ j)) = divisor (fun j => (χ j).symm (ζ' j)) →
          ∀ i, s i ζ = s i ζ') ∧
      ∀ O : Set (Fin k → ℂ), IsOpen O → O ⊆ univ.pi (fun j => (χ j).target) →
        ∀ s s' : (Fin k → ℂ) → F, ContDiffOn ℝ 1 s O → ContDiffOn ℝ 1 s' O →
          (∀ ζ ∈ O, Φ ζ (s ζ) = s ζ) → (∀ ζ ∈ O, Φ ζ (s' ζ) = s' ζ) → ∀ ζ ∈ O, ∀ v,
            fderiv ℝ (fun ζ => ⟪s ζ, s' ζ⟫_ℂ) ζ v =
              ⟪Φ ζ (fderiv ℝ s ζ v), s' ζ⟫_ℂ + ⟪s ζ, Φ ζ (fderiv ℝ s' ζ v)⟫_ℂ ∧
            Φ ζ (fderiv ℝ s ζ v + I • fderiv ℝ s ζ (I • v)) =
              fderiv ℝ s ζ v + I • fderiv ℝ s ζ (I • v)) ∧
    (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Z : ProductCycle R k ι) (m : ℕ)
      (q : Fin m × Fin 2 ≃ ι ⊕ ({j // Z.free j} × Fin 2)),
      Z.integral (fun t y =>
        let x := Z.pins t y
        let χ : Fin k → OpenPartialHomeomorph R.X ℂ := fun j => chartAt ℂ (x j)
        chernChar (M.ground W (a + ∑ l, Z.c t l • R.basis.e l) (divisor x) N).topologicalClosure m
          fun i i' => chern (M.basisPlot W N a χ) (Z.c t, fun j => χ j (x j))
            (Z.tangent t y (q i)) (Z.tangent t y (q i'))) =
      (3 : ℂ) ^ R.g * Z.integral (fun t y =>
        let x := Z.pins t y
        let χ : Fin k → OpenPartialHomeomorph R.X ℂ := fun j => chartAt ℂ (x j)
        (expForm m fun i i' => stateForm R N χ x (Z.tangent t y (q i)) (Z.tangent t y (q i')) : ℝ))) ∧
    (∀ (j : Fin k) (x : Fin k → R.X),
      ∫ y, M.tr W a (divisor (Function.update x j y)) N
        (chern (M.basisPlot W N a fun l => chartAt ℂ (Function.update x j y l))
          (0, fun l => chartAt ℂ (Function.update x j y l) (Function.update x j y l))
          (0, Pi.single j 1) (0, Pi.single j I)) / (3 ^ R.g * R.h.dens (chartAt ℂ y) (chartAt ℂ y y))
        ∂R.area = -(N : ℂ) - R.g / 3) ∧
    ∀ (D : R.X →₀ ℕ), D.degree = k → ∀ (m : ℕ) (I' : Fin m × Fin 2 → Fin R.g ⊕ Fin R.g),
      Function.Injective I' →
      ∫ t : Fin m × Fin 2 → ℝ in Icc 0 1,
        chernChar (M.ground W (a + ∑ q, t q • R.basis.e (I' q)) D N).topologicalClosure m (fun q q' =>
          chern (fun c : Fin R.g ⊕ Fin R.g → ℝ => M.P W (a + ∑ l, c l • R.basis.e l) D N)
            (∑ r, t r • Pi.single (I' r) 1) (Pi.single (I' q) 1) (Pi.single (I' q') 1)) =
      (3 : ℂ) ^ R.g * expForm m (fun q q' =>
        -(1 / 3) * symp (Pi.single (I' q) 1) (Pi.single (I' q') 1)) := by
  obtain ⟨o⟩ : Nonempty R.X := inferInstance
  obtain ⟨r, hr⟩ := exists_poleWeight o
  obtain ⟨B⟩ := exists_pinBundle KZ M N k hN hQ W a o r hr
  exact ⟨fun D hD => ground_rank KZ R A M N k hN hQ W a D hD, fun χ hχ => B.smooth hr χ hχ,
    fun χ hχ => holo_frame KZ M N k hN hQ W a χ hχ,
    fun ι _ _ Z m q => cycle_chern KZ M N k hN hQ W a ι Z m q,
    fun j x => pin_degree KZ M N k hN hQ W a j x,
    fun D hD m I' hI => (ground_chern KZ R A M N k hN hQ W a D hD).2 m I' hI⟩

/-! ### Protection on discs, and the response -/

/-- **Protection on discs** (Proposition 8.1). Let `K` be a compact subset of a coordinate disc of the
reference surface. At the filling `L² = 3 (N + g - 1) + k`, for every bounded measurement `A₀` in `K`, the
compression to the ground space is its normalized trace, up to a rapidly small error, uniformly in the
lines, the fluxes and the pins. -/
theorem protection (KZ : KlevtsovZvonkine) (TU : TorusUniformization)
    (R : RefSurface) (A : ℝ) (k : ℕ) (χ : OpenPartialHomeomorph R.X ℂ) (hχ : HolChart χ)
    (hdisc : χ.target = Metric.ball 0 1) (K : Set R.X) (hK : IsCompact K) (hKχ : K ⊆ χ.source) (m : ℕ) :
    ∃ C L₀ : ℝ, ∀ M : MagLine R A, L₀ ≤ M.L → ∀ N : ℕ, M.Filled N k →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (W : FockRep M.Space F) (a : closedForms R.X) (D : R.X →₀ ℕ), D.degree = k →
      ∀ A₀ ∈ W.fieldAlg (M.region K),
        ‖M.P W a D N * A₀ * M.P W a D N - (M.tr W a D N A₀ / 3 ^ R.g) • M.P W a D N‖ ≤
          C / M.L ^ m * ‖A₀‖ := by
  obtain ⟨C, L₀, h⟩ := protected_all DbarL2.dbarL2Estimate_holds KZ TU R A k χ hχ hdisc K hK hKχ m
  exact ⟨C, L₀, h⟩

/-- **The curvature** (Proposition 8.2), at the filling `L² = 3 (N + g - 1) + k`. The fluxes move in the
directions of the closed forms `b i`, and each pin moves in a compact part `K j` of a chart `χ j`. The ground
projection `Φ` is smooth, and up to rapidly small errors:

1. the curvature is a scalar for all pairs of directions, also where pins coincide;
2. for two fluxes, `(i/2π) F(b, b') = -(1/3) ∫ b ∧ b'`;
3. for two pins in disjoint compact sets the curvature vanishes;
4. if a pin moves in a compact set that is disjoint from `K'`, the covariant derivative of `P n_c P`
   vanishes for `c ∈ K'`, where `n_c` is the occupation of the normalized evaluation at `c`. -/
theorem response (KZ : KlevtsovZvonkine) (TU : TorusUniformization)
    (R : RefSurface) (A : ℝ) (k n : ℕ) (b : Fin n → closedForms R.X) (χ : Fin k → OpenPartialHomeomorph R.X ℂ)
    (hχ : ∀ j, HolChart (χ j)) (K : Fin k → Set ℂ) (hK : ∀ j, IsCompact (K j))
    (hKχ : ∀ j, K j ⊆ (χ j).target) (K' : Set R.X) (hK' : IsCompact K') (m : ℕ) :
    ∃ C L₀ : ℝ, ∀ M : MagLine R A, L₀ ≤ M.L → ∀ N : ℕ, M.Filled N k →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (W : FockRep M.Space F) (a : closedForms R.X) (ζ : Fin k → ℂ), (∀ j, ζ j ∈ K j) →
      let D := divisor fun j => (χ j).symm (ζ j)
      let Φ := M.plot W N a b χ 0
      ContDiffAt ℝ ∞ Φ (0, ζ) ∧ (∀ u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖curvature Φ (0, ζ) u v -
        (M.tr W a D N (curvature Φ (0, ζ) u v) / 3 ^ R.g) • M.P W a D N‖ ≤ C / M.L ^ m) ∧
      (∀ i i', ‖chern Φ (0, ζ) (Pi.single i 1, 0) (Pi.single i' 1, 0) +
        ((1 / 3 * pairing R.h R.area (b i) (b i') : ℝ) : ℂ) • M.P W a D N‖ ≤ C / M.L ^ m) ∧
      (∀ j l, Disjoint ((χ j).symm '' K j) ((χ l).symm '' K l) → ∀ ξ ξ' : ℂ, ‖ξ‖ ≤ 1 → ‖ξ'‖ ≤ 1 →
        ‖curvature Φ (0, ζ) (0, Pi.single j ξ) (0, Pi.single l ξ')‖ ≤ C / M.L ^ m) ∧
      ∀ j, Disjoint ((χ j).symm '' K j) K' → ∀ c ∈ K', ∀ e : M.Space, M.IsEval a c e → ∀ ξ : ℂ, ‖ξ‖ ≤ 1 →
        ‖Φ (0, ζ) * fderiv ℝ (fun p => Φ p * (W.cr ((‖e‖⁻¹ : ℂ) • e) * W.a ((‖e‖⁻¹ : ℂ) • e)) * Φ p)
          (0, ζ) (0, Pi.single j ξ) * Φ (0, ζ)‖ ≤ C / M.L ^ m := by
  obtain ⟨C, L₀, h⟩ := response_final DbarL2.dbarL2Estimate_holds KZ TU R A k n b χ hχ K hK hKχ K' hK' m
  obtain ⟨L₁, hs⟩ := plot_smooth DbarL2.dbarL2Estimate_holds R A k
  refine ⟨C, max L₀ L₁, fun M hM N hN F _ _ _ W a ζ hζ => ⟨?_, h M ((le_max_left _ _).trans hM) N hN F W a ζ hζ⟩⟩
  exact (hs M ((le_max_right _ _).trans hM) F W N a n k b χ hχ 0 (by simp)).contDiffAt
    ((isOpen_univ.prod (isOpen_set_pi finite_univ fun j _ => (χ j).open_target)).mem_nhds
      ⟨mem_univ _, fun j _ => hKχ j (hζ j)⟩)

/-- **The commutator of two flux loops** (Proposition 8.2, the relation for flux loops), at the filling
`L² = 3 (N + g - 1) + k`. For closed forms `b`, `b'` with integral periods, the transports `U_b`, `U_b'` of the ground space around the two loops satisfy
`U_b U_b' = exp (2πi/3 · ∫ b ∧ b') U_b' U_b` up to a rapidly small error. -/
theorem flux_loops (KZ : KlevtsovZvonkine) (TU : TorusUniformization)
    (R : RefSurface) (A : ℝ) (k : ℕ) (b b' : closedForms R.X) (G G' : R.X → ℂ) (hG : IsGauge b G)
    (hG' : IsGauge b' G') (m : ℕ) :
    ∃ C L₀ : ℝ, ∀ M : MagLine R A, L₀ ≤ M.L → ∀ N : ℕ, M.Filled N k →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (W : FockRep M.Space F) (a : closedForms R.X) (D : R.X →₀ ℕ), D.degree = k →
      ∀ ψ ∈ M.ground W a D N, ∃ φ₁ φ₂ φ₁₂ φ₂₁ : F,
        M.Loop W N a D b G ψ φ₁ ∧ M.Loop W N a D b' G' φ₁ φ₂₁ ∧
        M.Loop W N a D b' G' ψ φ₂ ∧ M.Loop W N a D b G φ₂ φ₁₂ ∧
        ‖φ₁₂ - exp (2 * Real.pi * I * pairing R.h R.area b b' / 3) • φ₂₁‖ ≤ C / M.L ^ m * ‖ψ‖ :=
  flux_loops_final DbarL2.dbarL2Estimate_holds KZ TU R A k b b' G G' hG hG' m

/-! ### Braiding -/

/-- **Braiding** (Theorem 9.3), at the filling `L² = 3 (N + g - 1) + k`. Let `n` of the `k` pins move along a fixed braid in a coordinate disc of
the reference surface, with exponent `b`, while the others are fixed at `Y` outside of the disc. The
transport of the ground space is `exp (iπ b / 3)` times the factor `exp (2πi ∑ᵢ ∫ α)` of the moving pins,
up to a rapidly small error. The factor is calibrated with a single pin that moves in the disc while the
`k - 1` other pins are at any fixed places `Z` outside. -/
theorem braiding (KZ : KlevtsovZvonkine) (TU : TorusUniformization)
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
            C / M.L ^ m * ‖ψ₀‖ :=
  braiding_final DbarL2.dbarL2Estimate_holds KZ TU R A k n χ hχ hdisc β b hb m

/-- **A circuit around a second pin** (Theorem 9.3, last statement), at the filling `L² = 3 (N + g - 1) + k`.
One pin runs along a closed path `γ` in a coordinate disc, a second pin rests in the disc at `y₀` or at `y₁`,
in two compact sets that `γ` does not meet, and all other pins rest outside of the disc. If the winding
number of `γ` is larger by one around the points of `K₁` than around those of `K₀`, the scalar of the
transport is multiplied by `exp (2πi / 3)`, up to a rapidly small error. -/
theorem circuit (KZ : KlevtsovZvonkine) (TU : TorusUniformization)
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
          ‖ψ 1 - (exp (2 * Real.pi * I / 3) * z) • ψ 0‖ ≤ C / M.L ^ m * ‖ψ 0‖ :=
  circuit_final DbarL2.dbarL2Estimate_holds KZ TU R A k χ hχ hdisc γ K₀ K₁ hK₀ hK₁ hKb₀ hKb₁ n h₀ h₁ m

/-! ### The charge of one pin -/

/-- **The charge of one pin** (Corollary 10.1), at the filling `L² = 3 (N + g - 1) + k`. Let `Z` be a disc
of the reference surface, or any measurable set. One pin moves from `x` in the interior of `Z` to `x'` in the exterior, and the other pins
`Y` are in the exterior. All these places are in fixed compact sets, and `x` and `x'` stay away from `Y`.
Then the number of electrons in `Z`, in any normalized ground states, grows by `1/3` up to a rapidly small
error. The operator `M.count` does not depend on the orthonormal basis `e`. -/
theorem charge (KZ : KlevtsovZvonkine) (TU : TorusUniformization)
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
            ⟪ψ, M.count W Z (fun i => (e i : M.Space)) ψ⟫_ℂ - 1 / 3‖ ≤ C / M.L ^ m :=
  charge_final DbarL2.dbarL2Estimate_holds KZ TU R A k Z hZ K K₁ K₂ hK hK₁ hK₂ hKZ hK₁Z hK₂Z hd m

end LaughlinBerry
