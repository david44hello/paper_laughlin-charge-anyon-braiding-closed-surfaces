-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.Vanish
public import LaughlinSurface.Square
public import LaughlinSurface.Local
public import LaughlinGap.Pair
public import LaughlinDefs
public import LaughlinGap.Pins

@[expose] public section

/-!
# The pinned Hamiltonian

For an effective divisor `D` of degree `k`, the pinned Hamiltonian is `H_D = H + dΓ(Π_D)`, where `Π_D`
projects to the orthogonal complement of the sections that vanish on `D`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace
open MeasureTheory Set Complex LaughlinGap

noncomputable section

namespace LaughlinSurface

variable {A : ℝ}

namespace PinnedModel

section

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The component of a holomorphic section in the trivialization chosen at `p` is analytic at `p`. -/
theorem analyticAt_component {E : HolLine X} (s : HolLine.HolSpace E) (p : X) :
    AnalyticAt ℂ (fun z => s.val (E.idx p) ((E.chart (E.idx p)).symm z)) (E.chart (E.idx p) p) := by
  have hp := E.idx_mem p
  have hs : E.IsHol s.val := Subtype.property (p := (· ∈ E.holSections)) s
  exact hs.analyticAt (E.chart_hol _) ((E.chart (E.idx p)).map_source hp)
    (by rwa [(E.chart (E.idx p)).left_inv hp])

/-- The `n`-th derivative at `p` of the component of a holomorphic section, as a linear functional. -/
def taylor (E : HolLine X) (p : X) (n : ℕ) : HolLine.HolSpace E →ₗ[ℂ] ℂ where
  toFun s := iteratedDeriv n (fun z => s.val (E.idx p) ((E.chart (E.idx p)).symm z))
    (E.chart (E.idx p) p)
  map_add' s t := iteratedDeriv_fun_add (analyticAt_component s p).contDiffAt
    (analyticAt_component t p).contDiffAt
  map_smul' a s := iteratedDeriv_const_mul a (analyticAt_component s p).contDiffAt

/-- A section whose derivatives of order `< D p` vanish at every `p` vanishes on `D`. -/
theorem mem_vanish_of_taylor {E : HolLine X} {D : X →₀ ℕ} {s : HolLine.HolSpace E}
    (h : ∀ p n, n < D p → taylor E p n s = 0) : s ∈ E.vanish D := fun p =>
  (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (analyticAt_component s p)).mpr
    fun n hn => h p n hn

end

/-- If a subspace `W` contains the kernel of a linear map to `M`, its codimension is at most the
dimension of `M`. -/
theorem finrank_orthogonal_le_of_ker_le {U M : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] {W : Submodule ℂ U} (Φ : U →ₗ[ℂ] M)
    (h : ∀ s, Φ s = 0 → s ∈ W) : Module.finrank ℂ Wᗮ ≤ Module.finrank ℂ M := by
  refine LinearMap.finrank_le_finrank_of_injective (f := Φ.domRestrict Wᗮ) ?_
  refine (injective_iff_map_eq_zero _).mpr fun s hs => Subtype.ext ?_
  exact inner_self_eq_zero.mp (s.2 s.1 (h s.1 hs))

end PinnedModel

namespace SurfaceModel

/-- The Hamiltonian `H = L₂(T* T)` on the Fock space of `U`. -/
def fockH (S : SurfaceModel A) : FockSpace S.U →L[ℂ] FockSpace S.U :=
  hamiltonian (fockCAR S.U) S.T

/-- The pinned Hamiltonian `H_D = H + dΓ(Π_D)` on the Fock space of `U`. -/
def pinned (S : SurfaceModel A) (D : S.X →₀ ℕ) : FockSpace S.U →L[ℂ] FockSpace S.U :=
  S.fockH + numberOn (fockCAR S.U) (S.vanish D)ᗮ

theorem near_mono (S : SurfaceModel A) {δ δ' : ℝ} (h : δ ≤ δ') (hS : S.Near δ) : S.Near δ' := by
  intro i z hz
  have hd := (S.h.scale (S.L ^ 2) S.L_pos).pos _ (S.E.chart_hol i) z hz
  obtain ⟨h1, h2⟩ := hS i z hz
  exact ⟨(mul_le_mul_of_nonneg_right (by linarith) hd.le).trans h1,
    h2.trans (mul_le_mul_of_nonneg_right (by linarith) hd.le)⟩

/-- A divisor of degree `k` imposes at most `k` conditions. -/
theorem finrank_vanish_le (S : SurfaceModel A) (D : S.X →₀ ℕ) :
    Module.finrank ℂ (S.vanish D)ᗮ ≤ D.degree := by
  let Φ : S.U →ₗ[ℂ] ((q : (p : D.support) × Fin (D p)) → ℂ) :=
    LinearMap.pi fun q => (PinnedModel.taylor S.E q.1 q.2).comp S.toU.toLinearMap
  have hΦ : ∀ s, Φ s = 0 → s ∈ S.vanish D := fun s hs => by
    refine PinnedModel.mem_vanish_of_taylor fun p n hn => ?_
    have hp : p ∈ D.support := Finsupp.mem_support_iff.mpr (by omega)
    exact congrFun hs ⟨⟨p, hp⟩, ⟨n, hn⟩⟩
  have hcard : Module.finrank ℂ ((q : (p : D.support) × Fin (D p)) → ℂ) = D.degree := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Finset.sum_coe_sort D.support D
  rw [← hcard]
  exact PinnedModel.finrank_orthogonal_le_of_ker_le Φ hΦ

end SurfaceModel

end LaughlinSurface
