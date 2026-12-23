-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinSurface.Geometry
public import LaughlinBerry.Fock
public import LaughlinDefs

@[expose] public section

/-!
# Approximate Heisenberg relations in dimension `3ᵍ`

If `2g` unitary matrices of size `3ᵍ` satisfy `U_a U_b = exp (2πi/3 · θ(a, b)) U_b U_a` approximately, a
matrix that almost commutes with all of them is almost a scalar.
-/

open Set Complex
open scoped InnerProductSpace

noncomputable section

namespace LaughlinBerry

/-- The commutator phase of two basis loops: `exp (2πi/3)` for `a_i, b_i`, its inverse for `b_i, a_i`, and
one for all other pairs. -/
def phase {g : ℕ} (l l' : Fin g ⊕ Fin g) : ℂ :=
  exp (2 * Real.pi * I * symp (Pi.single l 1) (Pi.single l' 1) / 3)

namespace Heisenberg

/-! ### The phases -/

section Phase

variable {g : ℕ}

lemma symp_single_of_ne {l l' : Fin g ⊕ Fin g} (h : l' ≠ l.swap) :
    symp (Pi.single l 1) (Pi.single l' 1) = 0 := by
  unfold symp
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases l with l | l <;> rcases l' with l' | l' <;> simp [Pi.single_apply] at h ⊢
  · rintro rfl rfl
    exact h rfl
  · rintro rfl rfl
    exact h rfl

lemma symp_single_inl (i : Fin g) :
    symp (Pi.single (Sum.inl i) 1) (Pi.single (Sum.inr i) 1) = 1 := by
  simp [symp, Pi.single_apply]

lemma symp_single_inr (i : Fin g) :
    symp (Pi.single (Sum.inr i) 1) (Pi.single (Sum.inl i) 1) = -1 := by
  simp [symp, Pi.single_apply]

lemma phase_of_ne {l l' : Fin g ⊕ Fin g} (h : l' ≠ l.swap) : phase l l' = 1 := by
  simp [phase, symp_single_of_ne h]

/-- The phase of a dual pair is a primitive third root of unity. -/
lemma phase_swap (l : Fin g ⊕ Fin g) : IsPrimitiveRoot (phase l l.swap) 3 := by
  have h3 : IsPrimitiveRoot (exp (2 * Real.pi * I / 3)) 3 := by
    simpa using Complex.isPrimitiveRoot_exp 3 (by norm_num)
  rcases l with i | i
  · simpa [phase, symp_single_inl] using h3
  · have : phase (Sum.inr i) (Sum.inr i : Fin g ⊕ Fin g).swap = (exp (2 * Real.pi * I / 3))⁻¹ := by
      rw [← Complex.exp_neg]
      simp only [phase, Sum.swap_inr, symp_single_inr]
      congr 1
      push_cast
      ring
    rw [this]
    exact h3.inv

lemma phase_ne_zero (l l' : Fin g ⊕ Fin g) : phase l l' ≠ 0 := exp_ne_zero _

/-- The commutation character of the monomial with exponents `n`. -/
def chi (n : Fin g ⊕ Fin g → Fin 3) (l' : Fin g ⊕ Fin g) : ℂ :=
  ((Finset.univ : Finset (Fin g ⊕ Fin g)).toList.map fun l => phase l l' ^ (n l : ℕ)).prod

lemma chi_swap (n : Fin g ⊕ Fin g → Fin 3) (l : Fin g ⊕ Fin g) :
    chi n l.swap = phase l l.swap ^ (n l : ℕ) := by
  rw [chi, Finset.prod_map_toList]
  refine Finset.prod_eq_single l (fun k _ hk => ?_) (by simp)
  rw [phase_of_ne, one_pow]
  intro h
  exact hk (Sum.swap_leftInverse.injective h).symm

lemma chi_ne_zero (n : Fin g ⊕ Fin g → Fin 3) (l' : Fin g ⊕ Fin g) : chi n l' ≠ 0 := by
  rw [chi, Finset.prod_map_toList]
  exact Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (phase_ne_zero _ _)

/-- Different monomials have different characters. -/
lemma exists_chi_ne {m n : Fin g ⊕ Fin g → Fin 3} (h : m ≠ n) : ∃ l', chi m l' ≠ chi n l' := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 h
  refine ⟨l.swap, fun he => hl ?_⟩
  rw [chi_swap, chi_swap] at he
  exact Fin.ext ((phase_swap l).pow_inj (m l).2 (n l).2 he)

end Phase

/-! ### Monomials in elements that commute up to phases -/

section Monomial

variable {A : Type} [Ring A] [Algebra ℂ A] {ι : Type}

lemma pow_mul_of_rel {x y : A} {c : ℂ} (h : x * y = c • (y * x)) (n : ℕ) :
    x ^ n * y = c ^ n • (y * x ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc x ^ (n + 1) * y = x ^ n * (x * y) := by rw [pow_succ, mul_assoc]
      _ = c • ((x ^ n * y) * x) := by rw [h, mul_smul_comm, mul_assoc]
      _ = c ^ (n + 1) • (y * x ^ (n + 1)) := by
        rw [ih, smul_mul_assoc, smul_smul, mul_assoc, ← pow_succ, ← pow_succ']

lemma list_prod_mul_of_rel (U : ι → A) (y : A) (c : ι → ℂ) (n : ι → ℕ)
    (h : ∀ l, U l * y = c l • (y * U l)) (L : List ι) :
    (L.map fun l => U l ^ n l).prod * y
      = (L.map fun l => c l ^ n l).prod • (y * (L.map fun l => U l ^ n l).prod) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [mul_assoc, ih, mul_smul_comm, ← mul_assoc, pow_mul_of_rel (h a), smul_mul_assoc, smul_smul,
      mul_assoc, mul_comm]

end Monomial

/-! ### Exact relations -/

section Exact

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

/-- The trace as a linear functional on the bounded operators. -/
def tr : (G →L[ℂ] G) →ₗ[ℂ] ℂ := LinearMap.trace ℂ G ∘ₗ ContinuousLinearMap.coeLM ℂ

omit [FiniteDimensional ℂ G] in
lemma tr_apply (X : G →L[ℂ] G) : tr X = LinearMap.trace ℂ G (X : G →ₗ[ℂ] G) := rfl

omit [FiniteDimensional ℂ G] in
lemma tr_mul_comm (X Y : G →L[ℂ] G) : tr (X * Y) = tr (Y * X) :=
  LinearMap.trace_mul_comm ℂ (X : G →ₗ[ℂ] G) (Y : G →ₗ[ℂ] G)

lemma tr_one : tr (1 : G →L[ℂ] G) = Module.finrank ℂ G := LinearMap.trace_one ℂ G

/-- An operator that commutes with a unitary up to a phase different from one has trace zero. -/
lemma tr_eq_zero_of_rel {X u : G →L[ℂ] G} (hu : u ∈ unitary (G →L[ℂ] G)) {c : ℂ} (hc : c ≠ 1)
    (h : X * u = c • (u * X)) : tr X = 0 := by
  have h1 : tr X = c * tr X := by
    calc tr X = tr (X * u * star u) := by rw [mul_assoc, Unitary.mul_star_self_of_mem hu, mul_one]
      _ = c * tr (u * (X * star u)) := by rw [h, smul_mul_assoc, map_smul, smul_eq_mul, mul_assoc]
      _ = c * tr X := by
        rw [tr_mul_comm, mul_assoc, Unitary.star_mul_self_of_mem hu, mul_one]
  have h2 : (c - 1) * tr X = 0 := by linear_combination -h1
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hc)

lemma star_mul_of_rel {W u : G →L[ℂ] G} (hW : W ∈ unitary (G →L[ℂ] G)) {c : ℂ} (hc : c ≠ 0)
    (h : W * u = c • (u * W)) : star W * u = c⁻¹ • (u * star W) := by
  have h1 : u * star W = c • (star W * u) := by
    calc u * star W = star W * (W * u) * star W := by
          rw [← mul_assoc (star W), Unitary.star_mul_self_of_mem hW, one_mul]
      _ = c • (star W * u) := by
          rw [h, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc,
            Unitary.mul_star_self_of_mem hW, mul_one]
  rw [h1, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- The ordered monomial `∏ U l ^ n l`. -/
def mono {g : ℕ} (U : Fin g ⊕ Fin g → G →L[ℂ] G) (n : Fin g ⊕ Fin g → Fin 3) : G →L[ℂ] G :=
  ((Finset.univ : Finset (Fin g ⊕ Fin g)).toList.map fun l => U l ^ (n l : ℕ)).prod

variable {g : ℕ} {U : Fin g ⊕ Fin g → G →L[ℂ] G}

lemma mono_mem (hU : ∀ l, U l ∈ unitary (G →L[ℂ] G)) (n : Fin g ⊕ Fin g → Fin 3) :
    mono U n ∈ unitary (G →L[ℂ] G) := by
  refine list_prod_mem fun x hx => ?_
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
  exact pow_mem (hU l) _

omit [FiniteDimensional ℂ G] in
lemma mono_mul (hr : ∀ l l', U l * U l' = phase l l' • (U l' * U l))
    (n : Fin g ⊕ Fin g → Fin 3) (l' : Fin g ⊕ Fin g) :
    mono U n * U l' = chi n l' • (U l' * mono U n) :=
  list_prod_mul_of_rel U (U l') (fun l => phase l l') (fun l => (n l : ℕ)) (fun l => hr l l') _

/-- The monomials are orthogonal for the trace form. -/
lemma tr_star_mono_mul (hU : ∀ l, U l ∈ unitary (G →L[ℂ] G))
    (hr : ∀ l l', U l * U l' = phase l l' • (U l' * U l)) {m n : Fin g ⊕ Fin g → Fin 3}
    (h : m ≠ n) : tr (star (mono U m) * mono U n) = 0 := by
  obtain ⟨l', hl⟩ := exists_chi_ne h
  refine tr_eq_zero_of_rel (hU l') (c := (chi m l')⁻¹ * chi n l') (fun he => hl ?_) ?_
  · exact ((inv_mul_eq_one₀ (chi_ne_zero m l')).1 he)
  · rw [mul_assoc, mono_mul hr, mul_smul_comm, ← mul_assoc,
      star_mul_of_rel (mono_mem hU m) (chi_ne_zero m l') (mono_mul hr m l'), smul_mul_assoc,
      smul_smul, mul_assoc, mul_comm]

lemma linearIndependent_mono (hG : Module.finrank ℂ G = 3 ^ g)
    (hU : ∀ l, U l ∈ unitary (G →L[ℂ] G))
    (hr : ∀ l l', U l * U l' = phase l l' • (U l' * U l)) : LinearIndependent ℂ (mono U) := by
  classical
  rw [linearIndependent_iff']
  intro s c hs m hm
  have h1 : tr (star (mono U m) * ∑ n ∈ s, c n • mono U n) = 0 := by rw [hs, mul_zero, map_zero]
  rw [Finset.mul_sum, map_sum, Finset.sum_eq_single m] at h1
  · rw [mul_smul_comm, map_smul, Unitary.star_mul_self_of_mem (mono_mem hU m), tr_one, hG,
      smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_right (Nat.cast_ne_zero.2 (by positivity))
  · intro n _ hn
    rw [mul_smul_comm, map_smul, tr_star_mono_mul hU hr hn.symm, smul_zero]
  · exact fun h => absurd hm h

lemma span_mono (hG : Module.finrank ℂ G = 3 ^ g) (hU : ∀ l, U l ∈ unitary (G →L[ℂ] G))
    (hr : ∀ l l', U l * U l' = phase l l' • (U l' * U l)) :
    Submodule.span ℂ (Set.range (mono U)) = ⊤ := by
  refine (linearIndependent_mono hG hU hr).span_eq_top_of_card_eq_finrank' ?_
  rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := G) (F' := G)).finrank_eq,
    Module.finrank_linearMap, hG]
  simp [pow_add]

omit [FiniteDimensional ℂ G] in
/-- A central operator is a scalar. -/
lemma eq_smul_one_of_central {Z : G →L[ℂ] G} (hZ : ∀ Y : G →L[ℂ] G, Z * Y = Y * Z) :
    ∃ c : ℂ, Z = c • (1 : G →L[ℂ] G) := by
  rcases subsingleton_or_nontrivial G with hs | hs
  · exact ⟨0, ContinuousLinearMap.ext fun x => Subsingleton.elim _ _⟩
  obtain ⟨y, hy⟩ := exists_norm_eq G (zero_le_one' ℝ)
  refine ⟨⟪y, Z y⟫_ℂ, ContinuousLinearMap.ext fun x => ?_⟩
  have h := congrArg (fun T : G →L[ℂ] G => T y)
    (hZ ((innerSL ℂ y).smulRight x))
  simpa [mul_apply_eq_comp, inner_self_eq_norm_sq_to_K, hy] using h

end Exact

/-! ### Spectral gaps and small commutators -/

section Cut

/-- A decreasing finite sequence that falls by at least `d γ` has a step of size at least `γ`. -/
lemma exists_cut {d : ℕ} {z : Fin d → ℝ} (hz : Antitone z) {γ : ℝ} (hγ : 0 < γ) {i j : Fin d}
    (hij : d * γ ≤ z i - z j) :
    ∃ s : Finset (Fin d), s.Nonempty ∧ sᶜ.Nonempty ∧ ∀ i ∈ s, ∀ j ∈ sᶜ, γ ≤ z i - z j := by
  classical
  by_contra hcon
  have hd : 0 < d := i.pos
  have step : ∀ k (hk : k + 1 < d), z ⟨k, by omega⟩ - z ⟨k + 1, hk⟩ < γ := by
    intro k hk
    by_contra hlt
    rw [not_lt] at hlt
    refine hcon ⟨Finset.univ.filter fun i => (i : ℕ) ≤ k, ⟨⟨k, by omega⟩, by simp⟩,
      ⟨⟨k + 1, hk⟩, by simp⟩, fun i hi j hj => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, not_le] at hi hj
    have h1 : z ⟨k, by omega⟩ ≤ z i := hz (Fin.le_def.2 hi)
    have h2 : z j ≤ z ⟨k + 1, hk⟩ := hz (Fin.le_def.2 hj)
    linarith
  have tele : ∀ k (hk : k < d), z ⟨0, hd⟩ - z ⟨k, hk⟩ ≤ k * γ := by
    intro k
    induction k with
    | zero => intro hk; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := step k hk
      push_cast
      linarith
  have h1 : z i ≤ z ⟨0, hd⟩ := hz (Fin.le_def.2 (Nat.zero_le _))
  have h2 := tele j j.2
  have h3 : ((j : ℕ) : ℝ) < d := by exact_mod_cast j.2
  have h4 := mul_lt_mul_of_pos_right h3 hγ
  have h5 : z ⟨(j : ℕ), j.2⟩ = z j := rfl
  linarith

/-- The upper part of a sequence with sum zero has a sum bounded below by the step. -/
lemma le_card_mul_sum {d : ℕ} {z : Fin d → ℝ} (h0 : ∑ i, z i = 0) {γ : ℝ} (hγ : 0 ≤ γ)
    {s : Finset (Fin d)} (hs : s.Nonempty) (hs' : sᶜ.Nonempty)
    (h : ∀ i ∈ s, ∀ j ∈ sᶜ, γ ≤ z i - z j) : γ ≤ d * ∑ i ∈ s, z i := by
  have h1 : ∑ i ∈ s, ∑ j ∈ sᶜ, γ ≤ ∑ i ∈ s, ∑ j ∈ sᶜ, (z i - z j) :=
    Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => h i hi j hj
  have h2 : ∑ i ∈ s, z i + ∑ i ∈ sᶜ, z i = 0 := by rw [Finset.sum_add_sum_compl, h0]
  have h3 : ((s.card : ℝ)) + (sᶜ.card : ℝ) = d := by
    have := Finset.card_add_card_compl s
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have h4 : ∑ i ∈ s, ∑ j ∈ sᶜ, (z i - z j) = d * ∑ i ∈ s, z i := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [← h3]
    linear_combination (-(s.card : ℝ)) * h2
  rw [h4] at h1
  refine le_trans ?_ h1
  simp only [Finset.sum_const, nsmul_eq_mul]
  have a1 : (1 : ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
  have a2 : (1 : ℝ) ≤ sᶜ.card := by exact_mod_cast hs'.card_pos
  have a3 : γ ≤ sᶜ.card * γ := le_mul_of_one_le_left hγ a2
  exact a3.trans (le_mul_of_one_le_left (hγ.trans a3) a1)

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ G)

lemma inner_mul_eq_sum (A A' : G →L[ℂ] G) (i : Fin d) :
    ⟪b i, (A * A') (b i)⟫_ℂ = ∑ j, ⟪b i, A (b j)⟫_ℂ * ⟪b j, A' (b i)⟫_ℂ := by
  have h := b.sum_inner_mul_inner (ContinuousLinearMap.adjoint A (b i)) (A' (b i))
  simp only [ContinuousLinearMap.adjoint_inner_left] at h
  rw [h]
  rfl

/-- In the trace of a commutator over a part `s` of a basis, only the entries between `s` and its
complement remain. -/
lemma sum_inner_commutator (A A' : G →L[ℂ] G) (s : Finset (Fin d)) :
    ∑ i ∈ s, ⟪b i, (A * A' - A' * A) (b i)⟫_ℂ
      = ∑ i ∈ s, ∑ j ∈ sᶜ, (⟪b i, A (b j)⟫_ℂ * ⟪b j, A' (b i)⟫_ℂ
          - ⟪b i, A' (b j)⟫_ℂ * ⟪b j, A (b i)⟫_ℂ) := by
  have h1 : ∀ i, ⟪b i, (A * A' - A' * A) (b i)⟫_ℂ
      = ∑ j ∈ s, (⟪b i, A (b j)⟫_ℂ * ⟪b j, A' (b i)⟫_ℂ - ⟪b i, A' (b j)⟫_ℂ * ⟪b j, A (b i)⟫_ℂ)
        + ∑ j ∈ sᶜ, (⟪b i, A (b j)⟫_ℂ * ⟪b j, A' (b i)⟫_ℂ
          - ⟪b i, A' (b j)⟫_ℂ * ⟪b j, A (b i)⟫_ℂ) := by
    intro i
    rw [Finset.sum_add_sum_compl, Finset.sum_sub_distrib, ← inner_mul_eq_sum, ← inner_mul_eq_sum,
      ← inner_sub_right]
    rfl
  simp only [h1, Finset.sum_add_distrib]
  have h2 : ∑ i ∈ s, ∑ j ∈ s, (⟪b i, A (b j)⟫_ℂ * ⟪b j, A' (b i)⟫_ℂ
      - ⟪b i, A' (b j)⟫_ℂ * ⟪b j, A (b i)⟫_ℂ) = 0 := by
    simp only [Finset.sum_sub_distrib]
    rw [sub_eq_zero, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [h2, zero_add]

variable {b}

/-- Entries between eigenvalues that are apart are bounded by the commutator. -/
lemma norm_entry_le {Z : G →L[ℂ] G} (hZ : IsSelfAdjoint Z) {z : Fin d → ℝ}
    (hb : ∀ i, Z (b i) = (z i : ℂ) • b i) (A : G →L[ℂ] G) {η γ : ℝ} (hγ : 0 < γ)
    (hA : ‖Z * A - A * Z‖ ≤ η) {i j : Fin d} (hij : γ ≤ |z i - z j|) :
    ‖⟪b i, A (b j)⟫_ℂ‖ ≤ η / γ := by
  have hs := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hZ) (b i) (A (b j))
  have h1 : ⟪b i, (Z * A - A * Z) (b j)⟫_ℂ = ((z i - z j : ℝ) : ℂ) * ⟪b i, A (b j)⟫_ℂ := by
    have h2 : (Z * A - A * Z) (b j) = Z (A (b j)) - (z j : ℂ) • A (b j) := by
      rw [← map_smul, ← hb]
      rfl
    have h3 : ⟪b i, Z (A (b j))⟫_ℂ = (z i : ℂ) * ⟪b i, A (b j)⟫_ℂ := by
      rw [← ContinuousLinearMap.coe_coe Z, ← hs, ContinuousLinearMap.coe_coe, hb, inner_smul_left,
        Complex.conj_ofReal]
    rw [h2, inner_sub_right, h3, inner_smul_right]
    push_cast
    ring
  have h4 : ‖⟪b i, (Z * A - A * Z) (b j)⟫_ℂ‖ ≤ η := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [b.norm_eq_one, one_mul]
    refine ((Z * A - A * Z).le_opNorm _).trans ?_
    rw [b.norm_eq_one, mul_one]
    exact hA
  rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h4
  rw [le_div_iff₀ hγ]
  calc ‖⟪b i, A (b j)⟫_ℂ‖ * γ ≤ ‖⟪b i, A (b j)⟫_ℂ‖ * |z i - z j| :=
        mul_le_mul_of_nonneg_left hij (norm_nonneg _)
    _ ≤ η := by rw [mul_comm]; exact h4

/-- The norm of a diagonal operator is at most the largest eigenvalue. -/
lemma norm_le_of_eigenvalues {Z : G →L[ℂ] G} (hZ : IsSelfAdjoint Z) {z : Fin d → ℝ}
    (hb : ∀ i, Z (b i) = (z i : ℂ) • b i) {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ i, |z i| ≤ ε) : ‖Z‖ ≤ ε := by
  refine Z.opNorm_le_bound hε fun x => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, ← b.sum_sq_norm_inner_right (Z x), ← b.sum_sq_norm_inner_right x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hs := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hZ) (b i) x
  have h3 : ⟪b i, Z x⟫_ℂ = (z i : ℂ) * ⟪b i, x⟫_ℂ := by
    rw [← ContinuousLinearMap.coe_coe Z, ← hs, ContinuousLinearMap.coe_coe, hb, inner_smul_left,
      Complex.conj_ofReal]
  rw [h3, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (h i) 2) (by positivity)

/-- **The quantitative form.** If `Z = i [A, A']` commutes with `A` and `A'` up to `η` and
`2 d³ η² < γ³`, then `‖Z‖ ≤ d γ`, where `d` is the dimension. -/
theorem norm_commutator_le (hd : Module.finrank ℂ G = d) {A A' : G →L[ℂ] G} (hA : IsSelfAdjoint A)
    (hA' : IsSelfAdjoint A') {η γ : ℝ} (hγ : 0 < γ) (hη : 2 * (d : ℝ) ^ 3 * η ^ 2 < γ ^ 3)
    (h : ‖I • (A * A' - A' * A) * A - A * (I • (A * A' - A' * A))‖ ≤ η)
    (h' : ‖I • (A * A' - A' * A) * A' - A' * (I • (A * A' - A' * A))‖ ≤ η) :
    ‖I • (A * A' - A' * A)‖ ≤ d * γ := by
  classical
  obtain ⟨Z, hZdef⟩ : ∃ Z, Z = I • (A * A' - A' * A) := ⟨_, rfl⟩
  rw [← hZdef] at h h' ⊢
  have hZ : IsSelfAdjoint Z := by
    rw [hZdef, isSelfAdjoint_iff, star_smul, star_sub, star_mul, star_mul, hA.star_eq, hA'.star_eq,
      Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hZ
  set b := hsym.eigenvectorBasis hd with hbdef
  set z := hsym.eigenvalues hd with hzdef
  have hb : ∀ i, Z (b i) = (z i : ℂ) • b i := fun i => hsym.apply_eigenvectorBasis hd i
  have hanti : Antitone z := hsym.eigenvalues_antitone hd
  have hη0 : 0 ≤ η := (norm_nonneg _).trans h
  -- partial traces
  have hpart : ∀ s : Finset (Fin d), ((∑ i ∈ s, z i : ℝ) : ℂ)
      = I * ∑ i ∈ s, ∑ j ∈ sᶜ, (⟪b i, A (b j)⟫_ℂ * ⟪b j, A' (b i)⟫_ℂ
          - ⟪b i, A' (b j)⟫_ℂ * ⟪b j, A (b i)⟫_ℂ) := by
    intro s
    rw [← sum_inner_commutator, Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← inner_smul_right]
    change _ = ⟪b i, (I • (A * A' - A' * A)) (b i)⟫_ℂ
    rw [← hZdef, hb, inner_smul_right, inner_self_eq_norm_sq_to_K, b.norm_eq_one]
    simp
  have hsum : ∑ i, z i = 0 := by
    have := hpart Finset.univ
    rw [Finset.compl_univ] at this
    exact_mod_cast (by simpa using this : ∑ i, (z i : ℂ) = 0)
  by_contra hcon
  rw [not_le] at hcon
  -- some eigenvalue is large
  have hdγ : (0 : ℝ) ≤ d * γ := by positivity
  obtain ⟨i₀, hi₀⟩ : ∃ i, d * γ < |z i| := by
    by_contra hall
    push Not at hall
    exact absurd (norm_le_of_eigenvalues hZ hb hdγ hall) (not_le.2 hcon)
  obtain ⟨i, j, hij⟩ : ∃ i j, d * γ ≤ z i - z j := by
    rcases le_or_gt 0 (z i₀) with h0 | h0
    · rw [abs_of_nonneg h0] at hi₀
      obtain ⟨j, -, hj⟩ : ∃ j ∈ Finset.univ, z j ≤ 0 :=
        Finset.exists_le_of_sum_le (f := z) (g := fun _ => (0 : ℝ)) ⟨i₀, Finset.mem_univ _⟩
          (by simp [hsum])
      exact ⟨i₀, j, by linarith⟩
    · rw [abs_of_neg h0] at hi₀
      obtain ⟨j, -, hj⟩ : ∃ j ∈ Finset.univ, 0 ≤ z j :=
        Finset.exists_le_of_sum_le (f := fun _ => (0 : ℝ)) (g := z) ⟨i₀, Finset.mem_univ _⟩
          (by simp [hsum])
      exact ⟨j, i₀, by linarith⟩
  obtain ⟨s, hs, hs', hgap⟩ := exists_cut hanti hγ hij
  have hlow := le_card_mul_sum hsum hγ.le hs hs' hgap
  -- the partial trace is small
  have hup : ∑ i ∈ s, z i ≤ (d : ℝ) ^ 2 * (2 * (η / γ) ^ 2) := by
    have e1 : ‖((∑ i ∈ s, z i : ℝ) : ℂ)‖ ≤ ∑ i ∈ s, ∑ j ∈ sᶜ, 2 * (η / γ) ^ 2 := by
      rw [hpart s, norm_mul, Complex.norm_I, one_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      have g1 : γ ≤ |z i - z j| := (hgap i hi j hj).trans (le_abs_self _)
      have g2 : γ ≤ |z j - z i| := by rw [abs_sub_comm]; exact g1
      have q0 : 0 ≤ η / γ := by positivity
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, two_mul, pow_two]
      exact add_le_add
        (mul_le_mul (norm_entry_le hZ hb A hγ h g1) (norm_entry_le hZ hb A' hγ h' g2)
          (norm_nonneg _) q0)
        (mul_le_mul (norm_entry_le hZ hb A' hγ h' g1) (norm_entry_le hZ hb A hγ h g2)
          (norm_nonneg _) q0)
    rw [Complex.norm_real] at e1
    refine (le_abs_self _).trans (e1.trans ?_)
    simp only [Finset.sum_const, nsmul_eq_mul]
    have c1 : (s.card : ℝ) ≤ d := by
      exact_mod_cast (Finset.card_le_univ s).trans_eq (Fintype.card_fin d)
    have c2 : (sᶜ.card : ℝ) ≤ d := by
      exact_mod_cast (Finset.card_le_univ sᶜ).trans_eq (Fintype.card_fin d)
    rw [← mul_assoc, pow_two (d : ℝ)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul c1 c2 (by positivity) (by positivity))
      (by positivity)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h1 : γ ≤ 2 * (d : ℝ) ^ 3 * η ^ 2 / γ ^ 2 := by
    refine hlow.trans ((mul_le_mul_of_nonneg_left hup hd0).trans_eq ?_)
    rw [div_pow]
    ring
  rw [le_div_iff₀ (by positivity)] at h1
  have h2 : γ * γ ^ 2 = γ ^ 3 := by ring
  linarith

end Cut

/-! ### Approximate relations, by compactness -/

section Compact

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

/-- An operator that commutes with all `U l` is the scalar given by its trace. -/
lemma eq_tr_smul_one {g : ℕ} (hG : Module.finrank ℂ G = 3 ^ g) {U : Fin g ⊕ Fin g → G →L[ℂ] G}
    (hU : ∀ l, U l ∈ unitary (G →L[ℂ] G)) (hr : ∀ l l', U l * U l' = phase l l' • (U l' * U l))
    {Z : G →L[ℂ] G} (hZ : ∀ l, Z * U l = U l * Z) : Z = (tr Z / 3 ^ g) • (1 : G →L[ℂ] G) := by
  have hmono : ∀ n, Commute Z (mono U n) := fun n => by
    refine Commute.list_prod_right _ _ fun x hx => ?_
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
    exact (show Commute Z (U l) from hZ l).pow_right _
  have hall : ∀ Y : G →L[ℂ] G, Z * Y = Y * Z := fun Y => by
    have hY : Y ∈ Submodule.span ℂ (Set.range (mono U)) := by
      rw [span_mono hG hU hr]; exact Submodule.mem_top
    induction hY using Submodule.span_induction with
    | mem x hx => obtain ⟨n, rfl⟩ := hx; exact hmono n
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, add_mul, hx, hy]
    | smul c x _ hx => rw [mul_smul_comm, smul_mul_assoc, hx]
  obtain ⟨c, hc⟩ := eq_smul_one_of_central hall
  have h1 : tr Z = c * 3 ^ g := by rw [hc, map_smul, tr_one, hG]; simp
  have h3 : (3 : ℂ) ^ g ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [h1, mul_div_cancel_right₀ _ h3]
  exact hc

/-- For approximate relations a matrix of norm one and trace zero has a commutator that is bounded below. -/
lemma exists_commutator_gap (g : ℕ) (hG : Module.finrank ℂ G = 3 ^ g) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ U : Fin g ⊕ Fin g → G →L[ℂ] G, (∀ l, U l ∈ unitary (G →L[ℂ] G)) →
      (∀ l l', ‖U l * U l' - phase l l' • (U l' * U l)‖ ≤ δ) →
      ∀ Z : G →L[ℂ] G, ‖Z‖ = 1 → tr Z = 0 → ∃ l, δ < ‖Z * U l - U l * Z‖ := by
  have : ProperSpace (G →L[ℂ] G) := FiniteDimensional.proper ℂ _
  let K : Set ((Fin g ⊕ Fin g → G →L[ℂ] G) × (G →L[ℂ] G)) :=
    {p | (∀ l, p.1 l ∈ unitary (G →L[ℂ] G)) ∧ ‖p.2‖ = 1 ∧ tr p.2 = 0}
  let f : (Fin g ⊕ Fin g → G →L[ℂ] G) × (G →L[ℂ] G) → ℝ := fun p =>
    ∑ l, ‖p.2 * p.1 l - p.1 l * p.2‖
      + ∑ l, ∑ l', ‖p.1 l * p.1 l' - phase l l' • (p.1 l' * p.1 l)‖
  have hf : Continuous f := by fun_prop
  have htr : Continuous (tr : (G →L[ℂ] G) →ₗ[ℂ] ℂ) := LinearMap.continuous_of_finiteDimensional _
  have hcl : IsClosed K := by
    have h1 : IsClosed {p : (Fin g ⊕ Fin g → G →L[ℂ] G) × (G →L[ℂ] G) |
        ∀ l, p.1 l ∈ unitary (G →L[ℂ] G)} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun l => isClosed_unitary.preimage (by fun_prop)
    exact h1.inter ((isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (htr.comp continuous_snd) continuous_const))
  have hbd : Bornology.IsBounded K := by
    refine (Metric.isBounded_closedBall (x := 0) (r := 1)).subset fun p hp => ?_
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    refine max_le ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun l => ?_) hp.2.1.le
    have : Nontrivial (G →L[ℂ] G) := ⟨p.2, 0, fun h => by simpa [h] using hp.2.1⟩
    exact (CStarRing.norm_of_mem_unitary (hp.1 l)).le
  have hK : IsCompact K := Metric.isCompact_of_isClosed_isBounded hcl hbd
  have hpos : ∀ p ∈ K, 0 < f p := by
    intro p hp
    have a1 : 0 ≤ ∑ l, ‖p.2 * p.1 l - p.1 l * p.2‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have a2 : 0 ≤ ∑ l, ∑ l', ‖p.1 l * p.1 l' - phase l l' • (p.1 l' * p.1 l)‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    refine lt_of_le_of_ne (add_nonneg a1 a2) fun h0 => ?_
    have b1 := (add_eq_zero_iff_of_nonneg a1 a2).1 h0.symm
    have c1 : ∀ l, p.2 * p.1 l = p.1 l * p.2 := fun l => sub_eq_zero.1 <| norm_eq_zero.1 <|
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => norm_nonneg _).1 b1.1 l (Finset.mem_univ l)
    have c2 : ∀ l l', p.1 l * p.1 l' = phase l l' • (p.1 l' * p.1 l) := fun l l' =>
      sub_eq_zero.1 <| norm_eq_zero.1 <|
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => norm_nonneg _).1
          ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _).1
            b1.2 l (Finset.mem_univ l)) l' (Finset.mem_univ l')
    have h := eq_tr_smul_one hG hp.1 c2 c1
    rw [hp.2.2, zero_div, zero_smul] at h
    have h1 := hp.2.1
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  obtain ⟨m, hm, hmin⟩ : ∃ m : ℝ, 0 < m ∧ ∀ p ∈ K, m ≤ f p := by
    rcases K.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun p hp => by rw [he] at hp; exact hp.elim⟩
    · obtain ⟨p, hp, hpm⟩ := hK.exists_isMinOn hne hf.continuousOn
      exact ⟨f p, hpos p hp, fun q hq => hpm hq⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Fintype.card (Fin g ⊕ Fin g) := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  have hD : 0 < N + N * N + 1 := by positivity
  refine ⟨m / (N + N * N + 1), by positivity, fun U hU hr Z hZ hZ0 => ?_⟩
  by_contra hcon
  push Not at hcon
  set δ := m / (N + N * N + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have h1 : f (U, Z) ≤ N * δ + N * (N * δ) := by
    refine add_le_add ?_ ?_
    · refine (Finset.sum_le_card_nsmul _ _ δ fun l _ => hcon l).trans_eq ?_
      rw [nsmul_eq_mul, hN]; rfl
    · refine (Finset.sum_le_card_nsmul _ _ (N * δ) fun l _ => ?_).trans_eq ?_
      · refine (Finset.sum_le_card_nsmul _ _ δ fun l' _ => hr l l').trans_eq ?_
        rw [nsmul_eq_mul, hN]; rfl
      · rw [nsmul_eq_mul, hN]; rfl
  have h2 : m ≤ f (U, Z) := hmin (U, Z) ⟨hU, hZ, hZ0⟩
  have h3 : δ * (N + N * N + 1) = m := div_mul_cancel₀ _ hD.ne'
  nlinarith

/-- The norm distance to the scalars is bounded by the commutators, on a fixed space. -/
lemma norm_sub_tr_le {g : ℕ} (hG : Module.finrank ℂ G = 3 ^ g) {δ : ℝ} (hδ : 0 < δ)
    {U : Fin g ⊕ Fin g → G →L[ℂ] G}
    (h : ∀ Z : G →L[ℂ] G, ‖Z‖ = 1 → tr Z = 0 → ∃ l, δ < ‖Z * U l - U l * Z‖)
    (Z : G →L[ℂ] G) {η : ℝ} (hη : 0 ≤ η) (hZ : ∀ l, ‖Z * U l - U l * Z‖ ≤ η) :
    ‖Z - (tr Z / 3 ^ g) • (1 : G →L[ℂ] G)‖ ≤ δ⁻¹ * η := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Z - (tr Z / 3 ^ g) • (1 : G →L[ℂ] G) := ⟨_, rfl⟩
  rw [← hY]
  rcases eq_or_ne Y 0 with h0 | h0
  · rw [h0, norm_zero]; positivity
  have hn : 0 < ‖Y‖ := norm_pos_iff.2 h0
  have h3 : (3 : ℂ) ^ g ≠ 0 := pow_ne_zero _ (by norm_num)
  have htr : tr Y = 0 := by
    rw [hY, map_sub, map_smul, tr_one, hG, smul_eq_mul]
    push_cast
    rw [div_mul_cancel₀ _ h3, sub_self]
  obtain ⟨l, hl⟩ := h (((‖Y‖⁻¹ : ℝ) : ℂ) • Y)
    (by rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
    (by rw [map_smul, htr, smul_zero])
  have hc : Y * U l - U l * Y = Z * U l - U l * Z := by
    rw [hY, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    abel
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, hc, norm_smul, Complex.norm_real, norm_inv,
    norm_norm] at hl
  have h4 : δ < ‖Y‖⁻¹ * η := hl.trans_le (mul_le_mul_of_nonneg_left (hZ l) (by positivity))
  rw [inv_mul_eq_div, lt_div_iff₀ hn] at h4
  rw [inv_mul_eq_div, le_div_iff₀ hδ]
  linarith

/-- The trace is invariant under a change of the space. -/
lemma tr_conj {G' : Type} [NormedAddCommGroup G'] [InnerProductSpace ℂ G'] [FiniteDimensional ℂ G']
    (e : G ≃ₗᵢ[ℂ] G') (X : G →L[ℂ] G) : tr (e.conjStarAlgEquiv X) = tr X :=
  LinearMap.trace_conj' (X : G →ₗ[ℂ] G) e.toLinearEquiv

lemma norm_conj {G' : Type} [NormedAddCommGroup G'] [InnerProductSpace ℂ G'] [FiniteDimensional ℂ G']
    (e : G ≃ₗᵢ[ℂ] G') (X : G →L[ℂ] G) : ‖e.conjStarAlgEquiv X‖ = ‖X‖ :=
  NonUnitalStarAlgHom.norm_map e.conjStarAlgEquiv e.conjStarAlgEquiv.injective X

end Compact

end Heisenberg

/-- **Exact relations are irreducible**: a matrix that commutes with all `U l` is a scalar. -/
theorem scalar_of_commute {g : ℕ} {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] (hG : Module.finrank ℂ G = 3 ^ g) (U : Fin g ⊕ Fin g → G →L[ℂ] G)
    (hU : ∀ l, U l ∈ unitary (G →L[ℂ] G)) (hr : ∀ l l', U l * U l' = phase l l' • (U l' * U l))
    (Z : G →L[ℂ] G) (hZ : ∀ l, Z * U l = U l * Z) :
    Z = (LinearMap.trace ℂ G (Z : G →ₗ[ℂ] G) / 3 ^ g) • (1 : G →L[ℂ] G) :=
  Heisenberg.eq_tr_smul_one hG hU hr hZ

/-- **Approximate relations**: there are `ε > 0` and `C`, depending only on `g`, such that a matrix that
commutes with all `U l` up to `η` is a scalar up to `C η`. -/
theorem scalar_of_almost_commute (g : ℕ) : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ (G : Type) [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [FiniteDimensional ℂ G], Module.finrank ℂ G = 3 ^ g →
    ∀ U : Fin g ⊕ Fin g → G →L[ℂ] G, (∀ l, U l ∈ unitary (G →L[ℂ] G)) →
      (∀ l l', ‖U l * U l' - phase l l' • (U l' * U l)‖ ≤ ε) →
      ∀ (Z : G →L[ℂ] G) (η : ℝ), 0 ≤ η → (∀ l, ‖Z * U l - U l * Z‖ ≤ η) →
        ‖Z - (LinearMap.trace ℂ G (Z : G →ₗ[ℂ] G) / 3 ^ g) • (1 : G →L[ℂ] G)‖ ≤ C * η := by
  obtain ⟨δ, hδ, hgap⟩ := Heisenberg.exists_commutator_gap
    (G := EuclideanSpace ℂ (Fin (3 ^ g))) g (by simp)
  refine ⟨δ, δ⁻¹, hδ, inv_pos.2 hδ, ?_⟩
  intro G _ _ _ hG U hU hr Z η hη hZ
  let e : G ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (3 ^ g)) :=
    ((stdOrthonormalBasis ℂ G).reindex (finCongr hG)).repr
  let φ := e.conjStarAlgEquiv
  have hφ : ∀ X, ‖φ X‖ = ‖X‖ := Heisenberg.norm_conj e
  have h := Heisenberg.norm_sub_tr_le (by simp) hδ (hgap (fun l => φ (U l))
    (fun l => Unitary.map_mem φ (hU l)) fun l l' => by
      have := hr l l'
      rwa [← hφ, map_sub, map_smul, map_mul, map_mul] at this) (φ Z) hη fun l => by
        have := hZ l
        rwa [← hφ, map_sub, map_mul, map_mul] at this
  have h1 : Heisenberg.tr (φ Z) = Heisenberg.tr Z := Heisenberg.tr_conj e Z
  rw [h1, ← map_one φ, ← map_smul, ← map_sub, hφ] at h
  exact h

/-- **Small commutators.** For each rank `r` and `ε > 0` there is `η > 0` such that the following holds.
Let `A`, `A'` be Hermitian matrices of size at most `r`, of any norm. If `Z = i [A, A']` has norm at most
one and commutes with `A` and `A'` up to `η`, then `‖Z‖ ≤ ε`. -/
theorem commutator_small (r : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧ ∀ (G : Type)
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G], Module.finrank ℂ G ≤ r →
    ∀ A A' : G →L[ℂ] G, IsSelfAdjoint A → IsSelfAdjoint A' →
      ‖I • (A * A' - A' * A)‖ ≤ 1 →
      ‖I • (A * A' - A' * A) * A - A * (I • (A * A' - A' * A))‖ ≤ η →
      ‖I • (A * A' - A' * A) * A' - A' * (I • (A * A' - A' * A))‖ ≤ η →
        ‖I • (A * A' - A' * A)‖ ≤ ε := by
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ, γ = ε / (r + 1) := ⟨_, rfl⟩
  have hr : (0 : ℝ) < r + 1 := by positivity
  have hγ : 0 < γ := by rw [hγdef]; positivity
  have hK : (0 : ℝ) < 4 * (r + 1) ^ 3 := by positivity
  refine ⟨min 1 (γ ^ 3 / (4 * (r + 1) ^ 3)), lt_min one_pos (by positivity), ?_⟩
  intro G _ _ _ hG A A' hA hA' _ h h'
  set η := min 1 (γ ^ 3 / (4 * ((r : ℝ) + 1) ^ 3)) with hη
  have h0 : 0 < η := lt_min one_pos (by positivity)
  have h1 : η ^ 2 ≤ η := by
    rw [pow_two]; exact mul_le_of_le_one_left h0.le (min_le_left _ _)
  have h2 : 4 * ((r : ℝ) + 1) ^ 3 * η ≤ γ ^ 3 := by
    have := min_le_right 1 (γ ^ 3 / (4 * ((r : ℝ) + 1) ^ 3))
    rw [← hη, le_div_iff₀ hK] at this
    linarith
  have hdr : (Module.finrank ℂ G : ℝ) ≤ r + 1 := by
    have : (Module.finrank ℂ G : ℝ) ≤ r := by exact_mod_cast hG
    linarith
  have h3 : (Module.finrank ℂ G : ℝ) ^ 3 ≤ (r + 1) ^ 3 := pow_le_pow_left₀ (by positivity) hdr 3
  have h4 : 2 * (Module.finrank ℂ G : ℝ) ^ 3 * η ^ 2 < γ ^ 3 := by
    have e1 : (Module.finrank ℂ G : ℝ) ^ 3 * η ^ 2 ≤ (r + 1) ^ 3 * η :=
      mul_le_mul h3 h1 (by positivity) (by positivity)
    have e2 : 0 < ((r : ℝ) + 1) ^ 3 * η := by positivity
    linarith
  refine (Heisenberg.norm_commutator_le rfl hA hA' hγ h4 h h').trans ?_
  calc (Module.finrank ℂ G : ℝ) * γ ≤ (r + 1) * γ := mul_le_mul_of_nonneg_right hdr hγ.le
    _ = ε := by rw [hγdef]; field_simp

end LaughlinBerry
