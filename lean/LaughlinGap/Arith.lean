-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinGap.Coeff

@[expose] public section

/-!
# The finite arithmetic

* The coupling matrices are orthogonal: `coup_orth`, `coup_complete`.
* The three-body comparison `cert3`. After the square roots cancel it is an inequality between
  integers for each relative level `z`.
* The four-body comparison `cert4`. After a positive diagonal rescaling the matrix `C4 D` becomes an
  integer matrix `M`, and the wedged vectors become integer vectors. A few integer vectors `v` are
  orthogonal to all of these. Therefore it suffices that `M + 2^160 ∑ v vᵀ` is positive definite,
  which is checked by elimination.
* The constants.
-/

open Finset

noncomputable section

namespace LaughlinGap

namespace Arith

/-! ### Orthogonality of the coupling matrix -/

open Polynomial in
/-- Homogeneous evaluation of a polynomial of degree at most `T`. -/
def hev (T : ℕ) (f : ℝ[X]) (α β : ℝ) : ℝ := ∑ p ∈ range (T + 1), f.coeff p * (α ^ p * β ^ (T - p))

open Polynomial in
theorem hev_mul_lin (T : ℕ) (f : ℝ[X]) (hf : f.coeff (T + 1) = 0) (a b α β : ℝ) :
    hev (T + 1) (f * (C a * X + C b)) α β = (a * α + b * β) * hev T f α β := by
  unfold hev
  have hc : ∀ p, (f * (C a * X + C b)).coeff p =
      a * (if p = 0 then 0 else f.coeff (p - 1)) + b * f.coeff p := by
    intro p
    rw [mul_add, coeff_add, coeff_mul_C, ← mul_assoc, mul_comm f (C a), mul_assoc, coeff_C_mul]
    cases p with
    | zero => simp [mul_comm]
    | succ n => simp [coeff_mul_X, mul_comm]
  simp only [hc, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_range_succ']
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel, ite_true,
      mul_zero, zero_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [show T + 1 - (p + 1) = T - p by omega, pow_succ]; ring
  · rw [Finset.sum_range_succ, hf]
    simp only [mul_zero, zero_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have : p ≤ T := by simpa [Nat.lt_succ_iff] using hp
    rw [show T + 1 - p = (T - p) + 1 by omega, pow_succ]; ring

open Polynomial in
/-- The polynomial `(u X - v)^z (v X + u)^n`. -/
def cp (u v : ℝ) (z n : ℕ) : ℝ[X] := (C u * X - C v) ^ z * (C v * X + C u) ^ n

open Polynomial in
theorem cp_natDegree (u v : ℝ) (z n : ℕ) : (cp u v z n).natDegree ≤ z + n := by
  unfold cp
  refine natDegree_mul_le.trans (add_le_add ?_ ?_)
  · refine natDegree_pow_le.trans ?_
    have : (C u * X - C v).natDegree ≤ 1 := by
      rw [sub_eq_add_neg, ← C_neg]; exact natDegree_linear_le
    nlinarith
  · refine natDegree_pow_le.trans ?_
    have : (C v * X + C u).natDegree ≤ 1 := natDegree_linear_le
    nlinarith

open Polynomial in
theorem cp_coeff_big (u v : ℝ) (z n : ℕ) : (cp u v z n).coeff (z + n + 1) = 0 :=
  coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (cp_natDegree u v z n))

open Polynomial in
theorem hev_cp (u v α β : ℝ) (z n : ℕ) :
    hev (z + n) (cp u v z n) α β = (u * α - v * β) ^ z * (v * α + u * β) ^ n := by
  induction n with
  | zero =>
    induction z with
    | zero => simp [hev, cp]
    | succ z ih =>
      have h1 : cp u v (z + 1) 0 = cp u v z 0 * (C u * X + C (-v)) := by
        simp [cp, pow_succ, sub_eq_add_neg]
      have h2 := hev_mul_lin (z + 0) (cp u v z 0) (cp_coeff_big u v z 0) u (-v) α β
      rw [ih, ← h1] at h2
      exact h2.trans (by ring)
  | succ n ih =>
    have h1 : cp u v z (n + 1) = cp u v z n * (C v * X + C u) := by
      simp [cp, pow_succ, mul_assoc]
    rw [h1, show z + (n + 1) = z + n + 1 by ring, hev_mul_lin _ _ (cp_coeff_big u v z n), ih]
    ring

open Polynomial in
/-- The generating function of the coupling polynomials, coefficient by coefficient. -/
theorem cp_gen (u v s : ℝ) (T p : ℕ) (hp : p ≤ T) :
    ∑ z ∈ range (T + 1), (T.choose z : ℝ) * s ^ z * (cp u v z (T - z)).coeff p =
      T.choose p * ((u * s + v) ^ p * (u - v * s) ^ (T - p)) := by
  have h1 : ∑ z ∈ range (T + 1), C ((T.choose z : ℝ) * s ^ z) * cp u v z (T - z) =
      (C (u * s + v) * X + C (u - v * s)) ^ T := by
    have h2 : (C (u * s + v) * X + C (u - v * s) : ℝ[X]) =
        C s * (C u * X - C v) + (C v * X + C u) := by
      simp only [C_add, C_mul, C_sub]; ring
    rw [h2, add_pow]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [cp, C_mul, mul_pow, C_pow, map_natCast]
    ring
  have h3 := congrArg (fun f => f.coeff p) h1
  simp only [finsetSum_coeff, coeff_C_mul] at h3
  rw [h3, add_pow, finsetSum_coeff, Finset.sum_eq_single p]
  · rw [mul_pow, ← C_pow, ← C_pow, mul_assoc, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    simp only [le_refl, ite_true, Nat.sub_self]
    rw [← C_eq_natCast, ← C_mul, coeff_C_zero]; ring
  · intro q _ hq
    rw [mul_pow, ← C_pow, ← C_pow, mul_assoc, mul_assoc, coeff_C_mul, ← C_eq_natCast, ← C_mul,
      mul_comm (X ^ q), coeff_C_mul, coeff_X_pow, ite_eq_right (Ne.symm hq)]
    simp
  · intro h; exact absurd (mem_range.2 (Nat.lt_succ_of_le hp)) h

open Polynomial in
theorem cp_orth {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) (T : ℕ) {z z' : ℕ} (hz : z ≤ T)
    (hz' : z' ≤ T) :
    (T.choose z : ℝ) * ∑ p ∈ range (T + 1), (p.factorial * (T - p).factorial : ℝ) *
      ((cp u v z (T - z)).coeff p * (cp u v z' (T - z')).coeff p) =
      if z = z' then (T.factorial : ℝ) else 0 := by
  set B : ℕ → ℝ := fun y => (T.choose y : ℝ) * ∑ p ∈ range (T + 1),
    (p.factorial * (T - p).factorial : ℝ) *
      ((cp u v y (T - y)).coeff p * (cp u v z' (T - z')).coeff p) with hB
  have h1 : ∀ s : ℝ, ∑ y ∈ range (T + 1), B y * s ^ y = T.factorial * s ^ z' := by
    intro s
    have h2 : ∑ y ∈ range (T + 1), B y * s ^ y = ∑ p ∈ range (T + 1),
        (p.factorial * (T - p).factorial : ℝ) * (cp u v z' (T - z')).coeff p *
          ∑ y ∈ range (T + 1), (T.choose y : ℝ) * s ^ y * (cp u v y (T - y)).coeff p := by
      simp only [hB, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun y _ => ?_
      ring
    have h3 : ∑ p ∈ range (T + 1),
        (p.factorial * (T - p).factorial : ℝ) * (cp u v z' (T - z')).coeff p *
          ∑ y ∈ range (T + 1), (T.choose y : ℝ) * s ^ y * (cp u v y (T - y)).coeff p =
        T.factorial * hev T (cp u v z' (T - z')) (u * s + v) (u - v * s) := by
      rw [hev, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpT : p ≤ T := by simpa [Nat.lt_succ_iff] using hp
      rw [cp_gen u v s T p hpT, ← Nat.choose_mul_factorial_mul_factorial hpT]
      push_cast; ring
    have h4 := hev_cp u v (u * s + v) (u - v * s) z' (T - z')
    rw [Nat.add_sub_cancel' hz'] at h4
    rw [h2, h3, h4]
    have e1 : u * (u * s + v) - v * (u - v * s) = s := by linear_combination s * huv
    have e2 : v * (u * s + v) + u * (u - v * s) = 1 := by linear_combination huv
    rw [e1, e2, one_pow, mul_one]
  have h5 : (∑ y ∈ range (T + 1), C (B y) * X ^ y : ℝ[X]) = C (T.factorial : ℝ) * X ^ z' := by
    refine Polynomial.funext fun s => ?_
    simpa [eval_finsetSum] using h1 s
  have h6 := congrArg (fun f => f.coeff z) h5
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, mem_range, Nat.lt_succ_of_le hz, ite_true] at h6
  exact h6

end Arith

/-- The coupling matrix is orthogonal in `z`. -/
theorem coup_orth {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) (T : ℕ) {z z' : ℕ} (hz : z ≤ T)
    (hz' : z' ≤ T) :
    ∑ p ∈ range (T + 1), coup u v z T p * coup u v z' T p = if z = z' then 1 else 0 := by
  have hc : ∀ p ∈ range (T + 1), coup u v z T p * coup u v z' T p =
      (√(z.factorial * (T - z).factorial : ℝ) * √(z'.factorial * (T - z').factorial : ℝ))⁻¹ *
        ((p.factorial * (T - p).factorial : ℝ) *
          ((Arith.cp u v z (T - z)).coeff p * (Arith.cp u v z' (T - z')).coeff p)) := by
    intro p hp
    have hpT : p ≤ T := by simpa [Nat.lt_succ_iff] using hp
    have h0 : (0 : ℝ) ≤ p.factorial * (T - p).factorial := by positivity
    simp only [coup, hz, hz', hpT, and_self, ite_true, Arith.cp]
    rw [Real.sqrt_div h0, Real.sqrt_div h0]
    have h1 := Real.mul_self_sqrt h0
    refine Eq.trans ?_ (congrArg (fun a : ℝ => (√(z.factorial * (T - z).factorial : ℝ) *
      √(z'.factorial * (T - z').factorial : ℝ))⁻¹ *
        (a * ((Arith.cp u v z (T - z)).coeff p * (Arith.cp u v z' (T - z')).coeff p))) h1)
    simp only [Arith.cp]
    ring
  rw [Finset.sum_congr rfl hc, ← Finset.mul_sum]
  have h2 := Arith.cp_orth huv T hz hz'
  have h3 : (T.choose z : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hz).ne'
  by_cases hzz : z = z'
  · subst hzz
    simp only [ite_true] at h2 ⊢
    have h4 : (0 : ℝ) < z.factorial * (T - z).factorial := by positivity
    rw [Real.mul_self_sqrt h4.le, inv_mul_eq_one₀ h4.ne']
    refine mul_left_cancel₀ h3 ?_
    rw [h2, ← Nat.choose_mul_factorial_mul_factorial hz]
    push_cast; ring
  · simp only [hzz, ite_false] at h2 ⊢
    rw [(mul_eq_zero.1 h2).resolve_left h3, mul_zero]

/-- The coupling matrix is orthogonal in `p`. -/
theorem coup_complete {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) (T : ℕ) {p p' : ℕ} (hp : p ≤ T)
    (hp' : p' ≤ T) :
    ∑ z ∈ range (T + 1), coup u v z T p * coup u v z T p' = if p = p' then 1 else 0 := by
  let A : Matrix (Fin (T + 1)) (Fin (T + 1)) ℝ := fun z p => coup u v z T p
  have h1 : A * A.transpose = 1 := by
    ext z z'
    rw [Matrix.mul_apply, Matrix.one_apply]
    change ∑ p : Fin (T + 1), coup u v z T p * coup u v z' T p = _
    rw [Fin.sum_univ_eq_sum_range (fun p => coup u v z T p * coup u v z' T p) (T + 1),
      coup_orth huv T (Nat.lt_succ_iff.1 z.2) (Nat.lt_succ_iff.1 z'.2)]
    simp [Fin.ext_iff]
  have h2 : A.transpose * A = 1 := mul_eq_one_comm.1 h1
  have h3 := congrFun (congrFun h2 ⟨p, Nat.lt_succ_of_le hp⟩) ⟨p', Nat.lt_succ_of_le hp'⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at h3
  change ∑ z : Fin (T + 1), coup u v z T p * coup u v z T p' = _ at h3
  rw [Fin.sum_univ_eq_sum_range (fun z => coup u v z T p * coup u v z T p') (T + 1)] at h3
  simpa [Fin.ext_iff] using h3

theorem eta_eq : eta = 93527408868499 / 10 ^ 14 := by
  norm_num [eta, rows, Row.lam]

namespace Arith

theorem entries_range : ∀ R ∈ rows, ∀ e ∈ R.entries,
    e.1 ≤ 7 ∧ e.2.1 ≤ 8 ∧ R.t ≤ e.1 + e.2.1 ∧ e.1 + e.2.1 ≤ R.t + 8 := by
  decide +kernel

end Arith

/-- The entries of the rows lie in the stated range. -/
theorem row_range : ∀ R ∈ rows, ∀ p j, R.a p j ≠ 0 →
    p ≤ 7 ∧ j ≤ 8 ∧ R.t ≤ p + j ∧ p + j ≤ R.t + 8 := by
  intro R hR p j ha
  unfold Row.a at ha
  split at ha
  · rename_i e he
    have h1 := List.mem_of_find?_eq_some he
    have h2 := List.find?_some he
    simp only [Bool.and_eq_true, beq_iff_eq] at h2
    have h3 := Arith.entries_range R hR e h1
    rw [h2.1, h2.2] at h3
    exact h3
  · exact absurd rfl ha

namespace Arith

/-! ### Integer coefficients of `(X - 1)^z (c X + 1)^n` -/

/-- The list of coefficients of `k + (c X + b) f`, from that of `f`. -/
def mulLin (c b : ℤ) : ℤ → List ℤ → List ℤ
  | k, [] => [k]
  | k, a :: l => (k + b * a) :: mulLin c b (c * a) l

/-- The coefficients of `(X - 1)^z`. -/
def plA : ℕ → List ℤ
  | 0 => [1]
  | z + 1 => mulLin 1 (-1) 0 (plA z)

/-- The coefficients of `(X - 1)^z (c X + 1)^n`. -/
def pl (c : ℤ) (z : ℕ) : ℕ → List ℤ
  | 0 => plA z
  | n + 1 => mulLin c 1 0 (pl c z n)

/-- `f n`, with `n` brought to normal form first when evaluated. -/
def withNat {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (m + 1)) n

theorem withNat_eq {α : Type} (n : ℕ) (f : ℕ → α) : withNat n f = f n := by
  cases n <;> rfl

/-- The entry number `p` of a list, zero beyond its end. -/
def nth (l : List ℤ) : ℕ → ℤ :=
  List.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0)
    (fun a _ ih p => Nat.rec (motive := fun _ => ℤ) a (fun q _ => ih q) p) l

/-- The coefficient of `X^p` in `(X - 1)^z (c X + 1)^n`. -/
def co (c : ℤ) (z n p : ℕ) : ℤ :=
  withNat z fun z => withNat n fun n => withNat p fun p => nth (pl c z n) p

open Polynomial in
/-- The polynomial with the given list of coefficients. -/
def toPoly : List ℤ → ℝ[X]
  | [] => 0
  | a :: l => C (a : ℝ) + X * toPoly l

open Polynomial in
theorem toPoly_coeff (l : List ℤ) : ∀ p, (toPoly l).coeff p = ((nth l p : ℤ) : ℝ) := by
  induction l with
  | nil => intro p; simp [toPoly, nth]
  | cons a l ih =>
    intro p
    cases p with
    | zero => simp [toPoly, nth]
    | succ p =>
      simp only [toPoly, coeff_add, coeff_C_succ, zero_add, coeff_X_mul, ih]
      rfl

open Polynomial in
theorem toPoly_mulLin (c b : ℤ) (l : List ℤ) : ∀ k,
    toPoly (mulLin c b k l) = C (k : ℝ) + (C (c : ℝ) * X + C (b : ℝ)) * toPoly l := by
  induction l with
  | nil => intro k; simp [toPoly, mulLin]
  | cons a l ih =>
    intro k
    simp only [toPoly, mulLin, ih]
    push_cast
    simp only [C_add, C_mul]
    ring

open Polynomial in
theorem toPoly_pl (c : ℤ) (z n : ℕ) :
    toPoly (pl c z n) = (X - 1) ^ z * (C (c : ℝ) * X + 1) ^ n := by
  induction n with
  | zero =>
    induction z with
    | zero => simp [pl, plA, toPoly]
    | succ z ih =>
      simp only [pl, plA, toPoly_mulLin] at ih ⊢
      rw [ih]; simp; ring
  | succ n ih =>
    simp only [pl, toPoly_mulLin, ih]
    simp; ring

open Polynomial in
theorem co_eq (c : ℤ) (z n p : ℕ) :
    ((co c z n p : ℤ) : ℝ) = ((X - 1) ^ z * (C (c : ℝ) * X + 1) ^ n : ℝ[X]).coeff p := by
  rw [co, withNat_eq, withNat_eq, withNat_eq, ← toPoly_coeff, toPoly_pl]

/-! ### The coupling coefficients in closed form -/

open Polynomial in
theorem s2_eq {z T p : ℕ} (hz : z ≤ T) (hp : p ≤ T) :
    s2 z T p = √((p.factorial * (T - p).factorial : ℝ) /
      (z.factorial * (T - z).factorial * 2 ^ T)) * co 1 z (T - z) p := by
  have h1 : ((C (1 / √2) * X - C (1 / √2)) ^ z * (C (1 / √2) * X + C (1 / √2)) ^ (T - z) : ℝ[X]) =
      C ((1 / √2) ^ T) * ((X - 1) ^ z * (C ((1 : ℤ) : ℝ) * X + 1) ^ (T - z)) := by
    have e1 : (C (1 / √2) * X - C (1 / √2) : ℝ[X]) = C (1 / √2) * (X - 1) := by ring
    have e2 : (C (1 / √2) * X + C (1 / √2) : ℝ[X]) = C (1 / √2) * (C ((1 : ℤ) : ℝ) * X + 1) := by
      simp; ring
    have e3 : (C (1 / √2) : ℝ[X]) ^ T = C (1 / √2) ^ z * C (1 / √2) ^ (T - z) := by
      rw [← pow_add, Nat.add_sub_cancel' hz]
    rw [e1, e2, mul_pow, mul_pow, C_pow, e3]; ring
  have h2 : ((1 / √2) ^ T : ℝ) = √(1 / 2 ^ T) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, div_pow, one_pow]
    congr 1
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
      Real.mul_self_sqrt (by norm_num)]
  rw [s2, coup, ite_eq_left ⟨hz, hp⟩, h1, coeff_C_mul, ← co_eq, h2, ← mul_assoc,
    ← Real.sqrt_mul (by positivity)]
  congr 2
  field_simp

open Polynomial in
theorem s3_eq {z T p : ℕ} (hz : z ≤ T) (hp : p ≤ T) :
    s3 z T p = √((p.factorial * (T - p).factorial * 2 ^ z : ℝ) /
      (z.factorial * (T - z).factorial * 3 ^ T * 2 ^ p)) * co 2 z (T - z) p := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have h22 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h23 : √(2 / 3) = √2 / (√3 : ℝ) := Real.sqrt_div (by norm_num) 3
  have h1 : ((C (1 / √3) * X - C √(2 / 3)) ^ z * (C √(2 / 3) * X + C (1 / √3)) ^ (T - z) : ℝ[X]) =
      C ((1 / √3) ^ T * √2 ^ z) *
        ((X - 1) ^ z * (C ((2 : ℤ) : ℝ) * X + 1) ^ (T - z)).comp (C (1 / √2) * X) := by
    have e1 : (C (1 / √3) * X - C √(2 / 3) : ℝ[X]) = C (1 / √3) * C √2 * (C (1 / √2) * X - 1) := by
      rw [mul_sub, ← mul_assoc, ← C_mul, ← C_mul, h23, mul_one]
      congr 3 <;> field_simp
    have e2 : (C √(2 / 3) * X + C (1 / √3) : ℝ[X]) =
        C (1 / √3) * (C ((2 : ℤ) : ℝ) * (C (1 / √2) * X) + 1) := by
      rw [mul_add, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul, h23, mul_one]
      have e4 : √2 / √3 = 1 / √3 * ((2 : ℤ) : ℝ) * (1 / √2) := by
        rw [eq_comm, mul_one_div, div_eq_iff h2.ne']
        push_cast
        linear_combination (-(1 / √3)) * h22
      rw [e4]
    rw [e1, e2, mul_pow, mul_pow, mul_pow]
    simp only [mul_comp, pow_comp, sub_comp, add_comp, X_comp, one_comp, C_comp]
    have e3 : (C (1 / √3) : ℝ[X]) ^ T = C (1 / √3) ^ z * C (1 / √3) ^ (T - z) := by
      rw [← pow_add, Nat.add_sub_cancel' hz]
    rw [C_mul, C_pow, C_pow, e3]; ring
  have h3 : ((1 / √3) ^ T * √2 ^ z * (1 / √2) ^ p : ℝ) = √(2 ^ z / (3 ^ T * 2 ^ p)) := by
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    have e : ((1 / √3) ^ T * √2 ^ z * (1 / √2) ^ p) * ((1 / √3) ^ T * √2 ^ z * (1 / √2) ^ p) =
        ((1 / √3) * (1 / √3)) ^ T * (√2 * √2) ^ z * ((1 / √2) * (1 / √2)) ^ p := by
      simp only [mul_pow]; ring
    rw [e, h22, div_mul_div_comm, div_mul_div_comm, h22, Real.mul_self_sqrt (by norm_num)]
    simp only [div_pow, one_pow, one_mul]
    field_simp
  have h4 : √((p.factorial * (T - p).factorial * 2 ^ z : ℝ) /
      (z.factorial * (T - z).factorial * 3 ^ T * 2 ^ p)) =
      √((p.factorial * (T - p).factorial : ℝ) / (z.factorial * (T - z).factorial)) *
        √(2 ^ z / (3 ^ T * 2 ^ p)) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; field_simp
  rw [s3, coup, ite_eq_left ⟨hz, hp⟩, h1, coeff_C_mul, comp_C_mul_X_coeff, ← co_eq, h4, ← h3]
  ring

theorem s3_zero {z T p : ℕ} (h : ¬ (z ≤ T ∧ p ≤ T)) : s3 z T p = 0 := by
  rw [s3, coup, ite_eq_right h]

/-! ### Sums over the entries of a row -/

/-- The entry at `(p, j)` of a list of entries. -/
def aL : List (ℕ × ℕ × ℤ) → ℕ → ℕ → ℤ
  | [], _, _ => 0
  | e :: l, p, j => if e.1 = p ∧ e.2.1 = j then e.2.2 else aL l p j

theorem a_eq_aL (R : Row) (p j : ℕ) : R.a p j = aL R.entries p j := by
  unfold Row.a
  induction R.entries with
  | nil => rfl
  | cons e l ih =>
    rw [List.find?_cons, aL]
    by_cases h : e.1 = p ∧ e.2.1 = j
    · simp [h]
    · have h' : (e.1 == p && e.2.1 == j) = false := by simpa using h
      rw [h', ite_eq_right h]; exact ih

theorem aL_zero (l : List (ℕ × ℕ × ℤ)) (p j : ℕ) (h : (p, j) ∉ l.map fun e => (e.1, e.2.1)) :
    aL l p j = 0 := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [List.map_cons, List.mem_cons, not_or, Prod.mk.injEq] at h
    rw [aL, ite_eq_right (fun h2 => h.1 ⟨h2.1.symm, h2.2.symm⟩), ih h.2]

theorem sum_aL (l : List (ℕ × ℕ × ℤ)) (hl : (l.map fun e => (e.1, e.2.1)).Nodup)
    (S : Finset (ℕ × ℕ)) (F : ℕ → ℕ → ℝ) :
    ∑ x ∈ S, (aL l x.1 x.2 : ℝ) * F x.1 x.2 =
      (l.map fun e => if (e.1, e.2.1) ∈ S then (e.2.2 : ℝ) * F e.1 e.2.1 else 0).sum := by
  induction l with
  | nil => simp [aL]
  | cons e l ih =>
    rw [List.map_cons, List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons, ← ih hl.2]
    have h1 : ∀ x ∈ S, (aL (e :: l) x.1 x.2 : ℝ) * F x.1 x.2 =
        (if (e.1, e.2.1) = x then (e.2.2 : ℝ) * F x.1 x.2 else 0) +
          (aL l x.1 x.2 : ℝ) * F x.1 x.2 := by
      rintro ⟨p, j⟩ _
      simp only [aL, Prod.mk.injEq]
      by_cases h : e.1 = p ∧ e.2.1 = j
      · have h2 : aL l p j = 0 := by
          refine aL_zero l p j ?_
          rw [← h.1, ← h.2]; exact hl.1
        simp [h, h2]
      · simp [h]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite_eq]

theorem rows_nodup : ∀ R ∈ rows, (R.entries.map fun e => (e.1, e.2.1)).Nodup := by
  decide +kernel

theorem rows_t : ∀ R ∈ rows, R.t ≤ 7 := by
  decide +kernel

theorem sum_a (R : Row) (hR : R ∈ rows) (S : Finset (ℕ × ℕ)) (F : ℕ → ℕ → ℝ) :
    ∑ x ∈ S, (R.a x.1 x.2 : ℝ) * F x.1 x.2 =
      (R.entries.map fun e => if (e.1, e.2.1) ∈ S then (e.2.2 : ℝ) * F e.1 e.2.1 else 0).sum := by
  simp only [a_eq_aL]
  exact sum_aL _ (rows_nodup R hR) S F

theorem cast_listsum (l : List ℤ) : ((l.sum : ℤ) : ℝ) = (l.map (Int.cast : ℤ → ℝ)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-! ### The three-body comparison -/

/-- The entries on the line `p + j = T`, paired with integer coefficients. -/
def Yz (R : Row) (z T : ℕ) : ℤ :=
  (R.entries.map fun e => if e.1 + e.2.1 = T then e.2.2 * co 2 z (T - z) e.1 else 0).sum

/-- One integer term of the three-body trace. -/
def tz (R : Row) (z T : ℕ) : ℤ :=
  if z ≤ T ∧ R.t ≤ T then
    ((2 ^ z * R.t.factorial * (T - R.t).factorial * 2 ^ (7 - R.t) * 3 ^ (15 - T) *
      (Nat.factorial 15 / (T - z).factorial) : ℕ) : ℤ) *
      (Yz R z T * (Yz R z T + 2 * R.l * co 2 z (T - z) R.t))
  else 0

/-- The integer three-body trace. -/
def ez (z : ℕ) : ℤ := (rows.map fun R => ((List.range 16).map fun T => tz R z T).sum).sum

theorem X_eq (R : Row) (hR : R ∈ rows) {z T : ℕ} (hz : z ≤ T) :
    R.X z T = √((R.t.factorial * (T - R.t).factorial * 2 ^ z : ℝ) /
      (z.factorial * (T - z).factorial * 3 ^ T * 2 ^ R.t)) * (Yz R z T / 10 ^ 7) := by
  have h1 : (Yz R z T : ℝ) = ∑ p ∈ range (T + 1), (R.a p (T - p) : ℝ) * co 2 z (T - z) p := by
    have h2 := sum_a R hR (antidiagonal T) (fun p _ => (co 2 z (T - z) p : ℝ))
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun p j => (R.a p j : ℝ) * (co 2 z (T - z) p : ℝ)) T] at h2
    rw [h2, Yz, cast_listsum, List.map_map]
    congr 1
    refine List.map_congr_left fun e _ => ?_
    simp only [Function.comp, Finset.HasAntidiagonal.mem_antidiagonal]
    split_ifs <;> simp
  rw [h1, Row.X, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpT : p ≤ T := by simpa [Nat.lt_succ_iff] using hp
  rw [s3_eq hz hpT, Row.al, Nat.add_sub_cancel' hpT]
  have h3 : √((R.t.factorial * (T - R.t).factorial * 2 ^ z : ℝ) /
      (z.factorial * (T - z).factorial * 3 ^ T * 2 ^ R.t)) =
      √(2 ^ p * R.t.factorial * (T - R.t).factorial / (2 ^ R.t * p.factorial * (T - p).factorial)) *
      √((p.factorial * (T - p).factorial * 2 ^ z : ℝ) /
        (z.factorial * (T - z).factorial * 3 ^ T * 2 ^ p)) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; field_simp
  rw [h3]; ring

theorem X_zero (R : Row) (hR : R ∈ rows) {z T : ℕ} (h : ¬ (z ≤ T ∧ R.t ≤ T)) : R.X z T = 0 := by
  refine Finset.sum_eq_zero fun p hp => ?_
  have hpT : p ≤ T := by simpa [Nat.lt_succ_iff] using hp
  by_cases hz : z ≤ T
  · have ha : R.a p (T - p) = 0 := by
      by_contra hne
      have h2 := (row_range R hR p (T - p) hne).2.2.1
      exact h ⟨hz, by omega⟩
    rw [Row.al, ha]; simp
  · rw [s3_zero (fun h2 => hz h2.1), mul_zero]

theorem term3_eq (R : Row) (hR : R ∈ rows) {z T : ℕ} (hT : T < 16) :
    (2 * R.lam * s3 z T R.t * R.X z T + R.X z T ^ 2) *
      (10 ^ 14 * 2 ^ 7 * 3 ^ 15 * z.factorial * (Nat.factorial 15 : ℕ)) = tz R z T := by
  by_cases h : z ≤ T ∧ R.t ≤ T
  · obtain ⟨hz, ht⟩ := h
    have ht7 := rows_t R hR
    rw [tz, ite_eq_left ⟨hz, ht⟩, X_eq R hR hz, s3_eq hz ht]
    have hdvd : (T - z).factorial ∣ Nat.factorial 15 := Nat.factorial_dvd_factorial (by omega)
    set K : ℝ := (R.t.factorial * (T - R.t).factorial * 2 ^ z : ℝ) /
      (z.factorial * (T - z).factorial * 3 ^ T * 2 ^ R.t) with hK
    have hK0 : 0 ≤ K := by positivity
    have hs : √K * √K = K := Real.mul_self_sqrt hK0
    have e1 : (2 : ℝ) ^ 7 = 2 ^ R.t * 2 ^ (7 - R.t) := by rw [← pow_add]; congr 1; omega
    have e2 : (3 : ℝ) ^ 15 = 3 ^ T * 3 ^ (15 - T) := by rw [← pow_add]; congr 1; omega
    have hKN : K * (2 ^ 7 * 3 ^ 15 * z.factorial * (Nat.factorial 15 : ℕ)) =
        2 ^ z * R.t.factorial * (T - R.t).factorial * 2 ^ (7 - R.t) * 3 ^ (15 - T) *
          ((Nat.factorial 15 : ℕ) / (T - z).factorial) := by
      rw [hK, e1, e2]; field_simp
    have hcast : (((2 ^ z * R.t.factorial * (T - R.t).factorial * 2 ^ (7 - R.t) * 3 ^ (15 - T) *
        (Nat.factorial 15 / (T - z).factorial) : ℕ) : ℤ) : ℝ) =
        2 ^ z * R.t.factorial * (T - R.t).factorial * 2 ^ (7 - R.t) * 3 ^ (15 - T) *
          ((Nat.factorial 15 : ℕ) / (T - z).factorial) := by
      rw [Int.cast_natCast, Nat.cast_mul,
        Nat.cast_div hdvd (by positivity : ((T - z).factorial : ℝ) ≠ 0)]
      push_cast; rfl
    rw [Int.cast_mul, hcast, ← hKN, Row.lam]
    push_cast
    generalize √K = q at hs ⊢
    rw [← hs]
    ring
  · rw [tz, ite_eq_right h, X_zero R hR h]; simp

theorem e3_eq (z : ℕ) :
    e3 z * (10 ^ 14 * 2 ^ 7 * 3 ^ 15 * z.factorial * (Nat.factorial 15 : ℕ)) = ez z := by
  rw [e3, ez, cast_listsum, List.map_map, ← List.sum_map_mul_right]
  congr 1
  refine List.map_congr_left fun R hR => ?_
  simp only [Function.comp]
  rw [Finset.sum_mul, cast_listsum, List.map_map, Finset.sum_congr rfl
    fun T hT => term3_eq R hR (z := z) (mem_range.1 hT)]
  rfl

/-- The integer form of the three-body comparison. -/
def chk3 (z : ℕ) : Bool :=
  decide (2 ^ (z + 1) * ez z ≤ 3 * (3 * z - 1) * (-1) ^ z *
    ((10 ^ 14 * 2 ^ 7 * 3 ^ 15 * z.factorial * Nat.factorial 15 : ℕ) : ℤ))

theorem chk3_all : ∀ z ∈ [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], chk3 z = true := by
  decide +kernel

end Arith

/-- The three-body comparison. -/
theorem cert3 {z : ℕ} (hz : z ≤ 15) (h : ¬ (z = 0 ∨ z = 1 ∨ z = 3)) : e3 z ≤ 3 / 2 * q3 z := by
  have h1 : Arith.chk3 z = true := Arith.chk3_all z (by simp; omega)
  have h2 := of_decide_eq_true h1
  have h3 : ((2 ^ (z + 1) * Arith.ez z : ℤ) : ℝ) ≤ ((3 * (3 * z - 1) * (-1) ^ z *
    ((10 ^ 14 * 2 ^ 7 * 3 ^ 15 * z.factorial * Nat.factorial 15 : ℕ) : ℤ) : ℤ) : ℝ) :=
    Int.cast_le.2 h2
  push_cast at h3
  rw [← Arith.e3_eq z] at h3
  have h4 : (0 : ℝ) < 10 ^ 14 * 2 ^ 7 * 3 ^ 15 * z.factorial * (Nat.factorial 15 : ℕ) := by
    positivity
  have h5 : (2 : ℝ) ^ (z + 1) * e3 z ≤ 3 * (3 * z - 1) * (-1) ^ z := by
    refine le_of_mul_le_mul_right ?_ h4
    calc _ = _ := by ring
      _ ≤ _ := h3
      _ = _ := by ring
  have h6 : q3 z = (3 * z - 1) * (-1) ^ z / 2 ^ z := by
    rw [q3, div_pow]; ring
  have h7 : (0 : ℝ) < 2 ^ z := by positivity
  rw [h6, ← mul_div_assoc, le_div_iff₀ h7]
  rw [pow_succ] at h5
  linarith

namespace Arith

/-! ### Triangular tables of integers -/

/-- A symmetric matrix, row by row from the diagonal on. -/
abbrev Tri := List (ℤ × List ℤ)

/-- Add the upper half of `u ⊗ v`. -/
def addOuter : List ℤ → List ℤ → Tri → Tri
  | x :: u, y :: v, (a, w) :: M =>
    (a + x * y, List.zipWith (fun b y' => b + x * y') w v) :: addOuter u v M
  | _, _, _ => []

/-- The diagonal matrix with entries `f r`. -/
def diagTri (f : ℕ → ℤ) : List ℕ → Tri
  | [] => []
  | r :: rs => (f r, rs.map fun _ => 0) :: diagTri f rs

/-- `a M - v ⊗ v`. -/
def subTri (a : ℤ) : List ℤ → Tri → Tri
  | x :: v, (b, w) :: M =>
    (a * b - x * x, List.zipWith (fun c y => a * c - x * y) w v) :: subTri a v M
  | _, _ => []

/-- Positivity by elimination, without division. -/
def pd : ℕ → Tri → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n + 1, (a, v) :: M => decide (0 < a) && pd n (subTri a v M)

/-- The product of two lists. -/
def idot : List ℤ → List ℤ → ℤ
  | x :: u, y :: v => x * y + idot u v
  | _, _ => 0

/-! ### The integer four-body matrices -/

/-- The odd numbers in `[1, D]`, in order. -/
def odL (D : ℕ) : List ℕ := (List.range ((D + 1) / 2)).map fun m => 2 * m + 1

/-- The integer coupling coefficient of the four-body vectors. -/
def Vc (D r T p j k : ℕ) : ℤ :=
  if r ≤ j + k then co 1 r (j + k - r) j * co 1 (D - r) (T - D) p else 0

/-- The entries of a row on the line `p + j = n`. -/
def flt (R : Row) (n : ℕ) : List (ℕ × ℕ × ℤ) := R.entries.filter fun e => e.1 + e.2.1 == n

/-- The contraction of a row with the four-body vector `r`. -/
def Xc (R : Row) (D T n k r : ℕ) : ℤ :=
  ((flt R n).map fun e => e.2.2 * ((2 ^ e.1 : ℕ) : ℤ) * Vc D r T e.1 e.2.1 k).sum

/-- The common weight of the terms with total level `T = t + i + k`. -/
def wt (D T t i k : ℕ) : ℕ :=
  t.factorial * i.factorial * k.factorial * ((23 - D).factorial / (T - D).factorial) *
    2 ^ (53 - t - 2 * T)

/-- The diagonal part. -/
def dg (D r : ℕ) : ℕ :=
  2 ^ (52 - r) * r.factorial * (D - r).factorial * (23 - D).factorial *
    ((if r = 1 then 2 * 10 ^ 14 else 0) + 3 * 10 ^ 8)

/-- All rows and pairs of shifted levels. -/
def ixs : List (Row × ℕ × ℕ) :=
  rows.flatMap fun R => (List.range 9).flatMap fun i => (List.range 9).map fun k => (R, i, k)

/-- Add the terms of one index. -/
def stepM (D : ℕ) (x : Row × ℕ × ℕ) (M : Tri) : Tri :=
  withNat (x.1.t + x.2.1 + x.2.2) fun T => withNat (x.1.t + x.2.1) fun n =>
    withNat (x.1.t + x.2.2) fun m => withNat x.2.1 fun i => withNat x.2.2 fun k =>
      if D ≤ T then
        addOuter ((odL D).map fun r => (wt D T x.1.t i k : ℤ) * Xc x.1 D T n k r)
          ((odL D).map fun s => Xc x.1 D T m i s) M
      else M

/-- The integer matrix of the comparison at relative level `D`. -/
def matT (D : ℕ) : Tri := ixs.foldr (stepM D) (diagTri (fun r => (dg D r : ℤ)) (odL D))

/-- Integer vectors orthogonal to the wedged four-body vectors, for `D = 5, …, 23`. -/
def kerT : List (List (List ℤ)) := [
  [[1, 0, -1],
    [0, 1, 2]],
  [[1, 0, 0],
    [0, 1, 0],
    [0, 0, 1]],
  [[2, 0, 0, -1],
    [0, 1, 0, 0],
    [0, 0, 2, 3]],
  [[1, 0, 0, 0],
    [0, 1, 0, -1],
    [0, 0, 1, 2]],
  [[4, 0, 0, 1, 0],
    [0, 2, 0, -3, -4],
    [0, 0, 4, 9, 12]],
  [[1, 0, 0, 0, 0],
    [0, 2, 0, 0, -1],
    [0, 0, 1, 0, 0],
    [0, 0, 0, 2, 3]],
  [[2, 0, 0, 1, 2, 2],
    [0, 1, 0, -2, -4, -5],
    [0, 0, 2, 5, 8, 10]],
  [[1, 0, 0, 0, 0, 0],
    [0, 4, 0, 0, 1, 0],
    [0, 0, 2, 0, -3, -4],
    [0, 0, 0, 4, 9, 12]],
  [[8, 0, 0, 5, 12, 18, 20],
    [0, 4, 0, -9, -20, -30, -36],
    [0, 0, 8, 21, 36, 50, 60]],
  [[1, 0, 0, 0, 0, 0, 0],
    [0, 2, 0, 0, 1, 2, 2],
    [0, 0, 1, 0, -2, -4, -5],
    [0, 0, 0, 2, 5, 8, 10]],
  [[10, 0, 0, 7, 18, 30, 40, 45],
    [0, 5, 0, -12, -28, -45, -60, -70],
    [0, 0, 10, 27, 48, 70, 90, 105]],
  [[1, 0, 0, 0, 0, 0, 0, 0],
    [0, 8, 0, 0, 5, 12, 18, 20],
    [0, 0, 4, 0, -9, -20, -30, -36],
    [0, 0, 0, 8, 21, 36, 50, 60]],
  [[4, 0, 0, 3, 8, 14, 20, 25, 28],
    [0, 2, 0, -5, -12, -20, -28, -35, -40],
    [0, 0, 4, 11, 20, 30, 40, 49, 56]],
  [[1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 10, 0, 0, 7, 18, 30, 40, 45],
    [0, 0, 5, 0, -12, -28, -45, -60, -70],
    [0, 0, 0, 10, 27, 48, 70, 90, 105]],
  [[14, 0, 0, 11, 30, 54, 80, 105, 126, 140],
    [0, 7, 0, -18, -44, -75, -108, -140, -168, -189],
    [0, 0, 14, 39, 72, 110, 150, 189, 224, 252]],
  [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 4, 0, 0, 3, 8, 14, 20, 25, 28],
    [0, 0, 2, 0, -5, -12, -20, -28, -35, -40],
    [0, 0, 0, 4, 11, 20, 30, 40, 49, 56]],
  [[16, 0, 0, 13, 36, 66, 100, 135, 168, 196, 216],
    [0, 8, 0, -21, -52, -90, -132, -175, -216, -252, -280],
    [0, 0, 16, 45, 84, 130, 180, 231, 280, 324, 360]],
  [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 14, 0, 0, 11, 30, 54, 80, 105, 126, 140],
    [0, 0, 7, 0, -18, -44, -75, -108, -140, -168, -189],
    [0, 0, 0, 14, 39, 72, 110, 150, 189, 224, 252]],
  [[6, 0, 0, 5, 14, 26, 40, 55, 70, 84, 96, 105],
    [0, 3, 0, -8, -20, -35, -52, -70, -88, -105, -120, -132],
    [0, 0, 6, 17, 32, 50, 70, 91, 112, 132, 150, 165]]]

/-- The vectors at relative level `D`. -/
def ker (D : ℕ) : List (List ℤ) := kerT.getD (D - 5) []

/-- Add a large multiple of the squares of the given vectors. -/
def pen (K : List (List ℤ)) (M : Tri) : Tri :=
  K.foldr (fun v M => addOuter (v.map fun a => 2 ^ 160 * a) v M) M

/-- Positivity of the comparison matrix off the given vectors. -/
def chkP (D : ℕ) : Bool := pd 12 (pen (ker D) (matT D))

/-- One term of the wedged vector. -/
def wz (D r x y j k : ℕ) : ℤ :=
  ((y : ℤ) - x) * ((x + y - 1).factorial * j.factorial * k.factorial : ℕ) * Vc D r D (x + y - 1) j k

/-- The wedged vector `r` on the quadruple `(x, y, j, k)`. -/
def Lq (D r x y j k : ℕ) : ℤ :=
  wz D r x y j k - wz D r x j y k + wz D r x k y j + wz D r y j x k - wz D r y k x j +
    wz D r j k x y

/-- The given vectors are orthogonal to the wedged ones. -/
def chkK (D : ℕ) : Bool :=
  (ker D).all (fun v => v.length == (D + 1) / 2) &&
  (List.range 5).all fun x => (List.range 8).all fun y => (List.range 12).all fun j =>
    withNat (D + 1 - (x + y + j)) fun k =>
      if x < y ∧ y < j ∧ j < k then
        (ker D).all fun v => idot v ((odL D).map fun r =>
          2 ^ r * ((D.factorial / (r.factorial * (D - r).factorial) : ℕ) : ℤ) * Lq D r x y j k) == 0
      else true

/-! ### Quadratic forms of triangular tables -/

/-- The product of a list of integers and a list of reals. -/
def dot : List ℤ → List ℝ → ℝ
  | x :: u, y :: v => x * y + dot u v
  | _, _ => 0

/-- The quadratic form of a triangular table. -/
def qf : Tri → List ℝ → ℝ
  | (a, v) :: M, x :: y => a * x ^ 2 + 2 * x * dot v y + qf M y
  | _, _ => 0

/-- The rows have the right lengths. -/
def Wf : Tri → Prop
  | [] => True
  | (_, v) :: M => v.length = M.length ∧ Wf M

theorem dot_nil (v : List ℤ) : dot v [] = 0 := by cases v <;> rfl

theorem qf_nil (M : Tri) : qf M [] = 0 := by cases M <;> rfl

theorem dot_zipWith (f : ℤ → ℤ → ℤ) (c d : ℝ) (hf : ∀ b e, ((f b e : ℤ) : ℝ) = c * b + d * e)
    (w : List ℤ) : ∀ (v : List ℤ) (y : List ℝ), w.length = v.length →
      dot (List.zipWith f w v) y = c * dot w y + d * dot v y := by
  induction w with
  | nil =>
    intro v y h
    have : v = [] := List.length_eq_zero_iff.1 h.symm
    subst this; simp [dot]
  | cons b w ih =>
    intro v y h
    cases v with
    | nil => simp at h
    | cons e v =>
      cases y with
      | nil => simp [dot]
      | cons x y =>
        rw [List.zipWith_cons_cons, dot, dot, dot, hf, ih v y (by simpa using h)]
        ring

theorem subTri_length (a : ℤ) (M : Tri) : ∀ v : List ℤ, v.length = M.length →
    (subTri a v M).length = M.length := by
  induction M with
  | nil => intro v _; cases v <;> rfl
  | cons r M ih =>
    intro v h
    cases v with
    | nil => simp at h
    | cons x v => simp [subTri, ih v (by simpa using h)]

theorem subTri_wf (a : ℤ) (M : Tri) : ∀ v : List ℤ, v.length = M.length → Wf M →
    Wf (subTri a v M) := by
  induction M with
  | nil => intro v _ _; cases v <;> trivial
  | cons r M ih =>
    intro v h hM
    cases v with
    | nil => simp at h
    | cons x v =>
      have hv : v.length = M.length := by simpa using h
      refine ⟨?_, ih v hv hM.2⟩
      rw [subTri_length a M v hv, List.length_zipWith, hM.1, hv, min_self]

theorem qf_subTri (a : ℤ) (M : Tri) : ∀ (v : List ℤ) (y : List ℝ), v.length = M.length → Wf M →
    qf (subTri a v M) y = a * qf M y - dot v y ^ 2 := by
  induction M with
  | nil =>
    intro v y h _
    have : v = [] := List.length_eq_zero_iff.1 h
    subst this; simp [subTri, qf, dot]
  | cons r M ih =>
    intro v y h hM
    obtain ⟨b, w⟩ := r
    cases v with
    | nil => simp at h
    | cons x v =>
      have hv : v.length = M.length := by simpa using h
      cases y with
      | nil => simp [dot_nil, qf_nil]
      | cons x0 y =>
        have h1 : w.length = v.length := hM.1.trans hv.symm
        rw [subTri, qf, qf, dot, ih v y hv hM.2,
          dot_zipWith (fun c y => a * c - x * y) a (-x) (fun b e => by push_cast; ring) w v y h1]
        push_cast; ring

theorem pd_sound (n : ℕ) : ∀ M : Tri, Wf M → pd n M = true → ∀ y, 0 ≤ qf M y := by
  induction n with
  | zero =>
    intro M _ h y
    cases M with
    | nil => simp [qf]
    | cons r M => simp [pd] at h
  | succ n ih =>
    intro M hM h y
    cases M with
    | nil => simp [qf]
    | cons r M =>
      obtain ⟨a, v⟩ := r
      cases y with
      | nil => simp [qf]
      | cons x y =>
        simp only [pd, Bool.and_eq_true, decide_eq_true_eq] at h
        have h1 := ih _ (subTri_wf a M v hM.1 hM.2) h.2 y
        rw [qf_subTri a M v y hM.1 hM.2] at h1
        have ha : (0 : ℝ) < a := by exact_mod_cast h.1
        rw [qf]
        refine nonneg_of_mul_nonneg_right (a := (a : ℝ)) ?_ ha
        have : (a : ℝ) * (a * x ^ 2 + 2 * x * dot v y + qf M y) =
            (a * x + dot v y) ^ 2 + (a * qf M y - dot v y ^ 2) := by ring
        rw [this]
        positivity

theorem addOuter_length (M : Tri) : ∀ u v : List ℤ, u.length = M.length → v.length = M.length →
    (addOuter u v M).length = M.length := by
  induction M with
  | nil => intro u v _ _; cases u <;> cases v <;> rfl
  | cons r M ih =>
    intro u v hu hv
    cases u with
    | nil => simp at hu
    | cons x u =>
      cases v with
      | nil => simp at hv
      | cons z v => simp [addOuter, ih u v (by simpa using hu) (by simpa using hv)]

theorem addOuter_wf (M : Tri) : ∀ u v : List ℤ, u.length = M.length → v.length = M.length →
    Wf M → Wf (addOuter u v M) := by
  induction M with
  | nil => intro u v _ _ _; cases u <;> cases v <;> trivial
  | cons r M ih =>
    intro u v hu hv hM
    cases u with
    | nil => simp at hu
    | cons x u =>
      cases v with
      | nil => simp at hv
      | cons z v =>
        have hu' : u.length = M.length := by simpa using hu
        have hv' : v.length = M.length := by simpa using hv
        refine ⟨?_, ih u v hu' hv' hM.2⟩
        rw [addOuter_length M u v hu' hv', List.length_zipWith, hM.1, hv', min_self]

theorem qf_addOuter_sq (c : ℤ) (M : Tri) : ∀ (v : List ℤ) (y : List ℝ), v.length = M.length →
    Wf M → qf (addOuter (v.map fun a => c * a) v M) y = qf M y + c * dot v y ^ 2 := by
  induction M with
  | nil =>
    intro v y h _
    have : v = [] := List.length_eq_zero_iff.1 h
    subst this; simp [addOuter, qf, dot]
  | cons r M ih =>
    intro v y h hM
    obtain ⟨b, w⟩ := r
    cases v with
    | nil => simp at h
    | cons x v =>
      have hv : v.length = M.length := by simpa using h
      cases y with
      | nil => simp [dot_nil, qf_nil]
      | cons x0 y =>
        have h1 : w.length = v.length := hM.1.trans hv.symm
        rw [List.map_cons, addOuter, qf, qf, dot, ih v y hv hM.2,
          dot_zipWith (fun b y' => b + c * x * y') 1 (c * x) (fun b e => by push_cast; ring)
            w v y h1]
        push_cast; ring

theorem pen_spec (K : List (List ℤ)) (M : Tri) (hM : Wf M) (hK : ∀ v ∈ K, v.length = M.length)
    (y : List ℝ) (hy : ∀ v ∈ K, dot v y = 0) :
    (pen K M).length = M.length ∧ Wf (pen K M) ∧ qf (pen K M) y = qf M y := by
  induction K with
  | nil => exact ⟨rfl, hM, rfl⟩
  | cons v K ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun v hv => hK v (List.mem_cons_of_mem _ hv))
      (fun v hv => hy v (List.mem_cons_of_mem _ hv))
    have hv : v.length = (pen K M).length := by rw [h1]; exact hK v List.mem_cons_self
    have e : pen (v :: K) M = addOuter (v.map fun a => 2 ^ 160 * a) v (pen K M) := rfl
    rw [e]
    refine ⟨?_, ?_, ?_⟩
    · rw [addOuter_length _ _ _ (by rw [List.length_map, hv]) hv, h1]
    · exact addOuter_wf _ _ _ (by rw [List.length_map, hv]) hv h2
    · rw [qf_addOuter_sq _ _ _ _ hv h2, h3, hy v List.mem_cons_self]; simp

/-- The table of a symmetric function. -/
def triOf (m : ℕ → ℕ → ℤ) : List ℕ → Tri
  | [] => []
  | r :: rs => (m r r, rs.map (m r)) :: triOf m rs

theorem triOf_length (m : ℕ → ℕ → ℤ) (rs : List ℕ) : (triOf m rs).length = rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [triOf, ih]

theorem triOf_wf (m : ℕ → ℕ → ℤ) (rs : List ℕ) : Wf (triOf m rs) := by
  induction rs with
  | nil => trivial
  | cons r rs ih => exact ⟨by rw [List.length_map, triOf_length], ih⟩

theorem dot_map (f : ℕ → ℤ) (w : ℕ → ℝ) (rs : List ℕ) :
    dot (rs.map f) (rs.map w) = (rs.map fun s => (f s : ℝ) * w s).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [dot, ih]

theorem qf_triOf (m : ℕ → ℕ → ℤ) (hm : ∀ r s, m r s = m s r) (w : ℕ → ℝ) (rs : List ℕ) :
    qf (triOf m rs) (rs.map w) =
      (rs.map fun r => (rs.map fun s => (m r s : ℝ) * (w r * w s)).sum).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [triOf, List.map_cons, qf, ih, dot_map, List.sum_cons, List.sum_map_add]
    have h1 : (rs.map fun s => (m r s : ℝ) * (w r * w s)).sum =
        w r * (rs.map fun s => (m r s : ℝ) * w s).sum := by
      rw [← List.sum_map_mul_left]
      exact congrArg List.sum (List.map_congr_left fun s _ => by ring)
    have h2 : (rs.map fun s => (m s r : ℝ) * (w s * w r)).sum =
        w r * (rs.map fun s => (m r s : ℝ) * w s).sum := by
      rw [← List.sum_map_mul_left]
      exact congrArg List.sum (List.map_congr_left fun s _ => by rw [hm s r]; ring)
    rw [h1, h2]; ring

theorem addOuter_triOf (m : ℕ → ℕ → ℤ) (f g : ℕ → ℤ) (rs : List ℕ) :
    addOuter (rs.map f) (rs.map g) (triOf m rs) = triOf (fun r s => m r s + f r * g s) rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [triOf, List.map_cons, addOuter, ih]
    congr 2
    rw [List.zipWith_map, List.zipWith_self]

theorem diagTri_eq (f : ℕ → ℤ) (rs : List ℕ) (h : rs.Nodup) :
    diagTri f rs = triOf (fun r s => if r = s then f r else 0) rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.nodup_cons] at h
    simp only [diagTri, triOf, ite_true, ih h.2]
    congr 2
    refine List.map_congr_left fun s hs => ?_
    rw [ite_eq_right]
    rintro rfl; exact h.1 hs

/-! ### The matrix as a function -/

/-- One term of the matrix. -/
def dl (D : ℕ) (x : Row × ℕ × ℕ) (r s : ℕ) : ℤ :=
  if D ≤ x.1.t + x.2.1 + x.2.2 then
    (wt D (x.1.t + x.2.1 + x.2.2) x.1.t x.2.1 x.2.2 : ℤ) *
      Xc x.1 D (x.1.t + x.2.1 + x.2.2) (x.1.t + x.2.1) x.2.2 r *
      Xc x.1 D (x.1.t + x.2.1 + x.2.2) (x.1.t + x.2.2) x.2.1 s
  else 0

/-- The integer matrix of the comparison. -/
def mZ (D r s : ℕ) : ℤ := (if r = s then (dg D r : ℤ) else 0) +
  (rows.map fun R => ∑ i ∈ range 9, ∑ k ∈ range 9, dl D (R, i, k) r s).sum

theorem odL_nodup (D : ℕ) : (odL D).Nodup :=
  List.Nodup.map (fun a b h => by simpa using h) List.nodup_range

theorem mem_odL {D r : ℕ} : r ∈ odL D ↔ r ∈ odds D := by
  simp only [odL, odds, List.mem_map, List.mem_range, mem_filter, mem_Icc]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨by omega, m, rfl⟩
  · rintro ⟨h, m, rfl⟩
    exact ⟨m, by omega, rfl⟩

theorem odL_length (D : ℕ) : (odL D).length = (D + 1) / 2 := by simp [odL]

theorem sum_odds (D : ℕ) (f : ℕ → ℝ) : ∑ r ∈ odds D, f r = ((odL D).map f).sum := by
  have h : odds D = (odL D).toFinset := by ext r; rw [List.mem_toFinset, mem_odL]
  rw [h, List.sum_toFinset f (odL_nodup D)]

theorem stepM_triOf (D : ℕ) (x : Row × ℕ × ℕ) (m : ℕ → ℕ → ℤ) :
    stepM D x (triOf m (odL D)) = triOf (fun r s => m r s + dl D x r s) (odL D) := by
  simp only [stepM, withNat_eq]
  by_cases h : D ≤ x.1.t + x.2.1 + x.2.2
  · rw [ite_eq_left h, addOuter_triOf]
    simp only [dl, ite_eq_left h]
  · rw [ite_eq_right h]
    simp only [dl, ite_eq_right h, add_zero]

theorem foldr_stepM (D : ℕ) (m : ℕ → ℕ → ℤ) (l : List (Row × ℕ × ℕ)) :
    l.foldr (stepM D) (triOf m (odL D)) =
      triOf (fun r s => m r s + (l.map fun x => dl D x r s).sum) (odL D) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.foldr_cons, ih, stepM_triOf]
    congr 1
    funext r s
    rw [List.map_cons, List.sum_cons]; ring

theorem sum_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → ℤ) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem matT_eq (D : ℕ) : matT D = triOf (mZ D) (odL D) := by
  rw [matT, diagTri_eq _ _ (odL_nodup D), foldr_stepM]
  congr 1
  funext r s
  rw [mZ, ixs, sum_flatMap]
  congr 2
  refine List.map_congr_left fun R _ => ?_
  rw [sum_flatMap]
  simp only [List.map_map]
  rfl

theorem dl_symm (D : ℕ) (R : Row) (i k r s : ℕ) : dl D (R, i, k) r s = dl D (R, k, i) s r := by
  have h : R.t + k + i = R.t + i + k := by omega
  have hw : wt D (R.t + i + k) R.t k i = wt D (R.t + i + k) R.t i k := by
    unfold wt; ring
  simp only [dl, h, hw]
  split_ifs <;> ring

theorem mZ_symm (D r s : ℕ) : mZ D r s = mZ D s r := by
  unfold mZ
  congr 1
  · by_cases h : r = s
    · subst h; rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  · refine congrArg List.sum (List.map_congr_left fun R _ => ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => dl_symm D R k i r s

/-- What the two integer checks give. -/
theorem form_nonneg {D : ℕ} (hP : chkP D = true) (hl : ∀ v ∈ ker D, v.length = (D + 1) / 2)
    (w : ℕ → ℝ) (hw : ∀ v ∈ ker D, dot v ((odL D).map w) = 0) :
    0 ≤ ∑ r ∈ odds D, ∑ s ∈ odds D, (mZ D r s : ℝ) * (w r * w s) := by
  have h1 := pen_spec (ker D) (matT D) (by rw [matT_eq]; exact triOf_wf _ _)
    (fun v hv => by rw [hl v hv, matT_eq, triOf_length, odL_length]) ((odL D).map w) hw
  have h2 := pd_sound 12 _ h1.2.1 hP ((odL D).map w)
  rw [h1.2.2, matT_eq, qf_triOf _ (mZ_symm D)] at h2
  simp only [sum_odds]
  exact h2

/-! ### The four-body coefficients in closed form -/

/-- The square of the normalization of the four-body vector `r`. -/
def Gr (D r : ℕ) : ℝ := 2 ^ r / (r.factorial * (D - r).factorial)

theorem Gr_pos (D r : ℕ) : 0 < Gr D r := by unfold Gr; positivity

theorem s4_eq {D r T p j k : ℕ} (hr : r ≤ D) (hD : D ≤ T) (hT : p + j + k = T) :
    s4 D r p j k = √(2 * 2 ^ r * (j.factorial * k.factorial * p.factorial) /
      (r.factorial * (D - r).factorial * (T - D).factorial * 2 ^ (j + k) * 2 ^ T)) *
        Vc D r T p j k := by
  by_cases h : r ≤ j + k
  · rw [s4, ite_eq_left ⟨hr, h, hT ▸ hD⟩, Vc, ite_eq_left h, hT,
      s2_eq h (Nat.le_add_right j k), s2_eq (by omega : D - r ≤ T - r) (by omega : p ≤ T - r),
      Nat.add_sub_cancel_left, show T - r - p = j + k - r by omega,
      show T - r - (D - r) = T - D by omega]
    have e1 : (2 : ℝ) ^ T = 2 ^ r * 2 ^ (T - r) := by rw [← pow_add]; congr 1; omega
    have e2 : √(2 * 2 ^ r * (j.factorial * k.factorial * p.factorial) /
        (r.factorial * (D - r).factorial * (T - D).factorial * 2 ^ (j + k) * 2 ^ T) : ℝ) =
        √2 * √((j.factorial * k.factorial : ℝ) /
            (r.factorial * (j + k - r).factorial * 2 ^ (j + k))) *
          √((p.factorial * (j + k - r).factorial : ℝ) /
            ((D - r).factorial * (T - D).factorial * 2 ^ (T - r))) := by
      rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by positivity), e1]
      congr 1; field_simp
    rw [e2]; push_cast; ring
  · rw [s4, ite_eq_right (fun h2 => h h2.2.1), Vc, ite_eq_right h]; simp

/-- The common denominator. -/
def Nd (D : ℕ) : ℝ := 10 ^ 14 * 2 ^ 52 * (23 - D).factorial

theorem Nd_pos (D : ℕ) : 0 < Nd D := by unfold Nd; positivity

/-- The radicals cancel in a four-body term. -/
theorem sqrt4 {D r s t i k p j q h T : ℕ} (h1 : p + j = t + i) (h2 : q + h = t + k)
    (hT : T = t + i + k) :
    √(2 ^ p * t.factorial * i.factorial / (2 ^ t * p.factorial * j.factorial) : ℝ) *
      √(2 ^ q * t.factorial * k.factorial / (2 ^ t * q.factorial * h.factorial) : ℝ) *
      (√(2 * 2 ^ r * (j.factorial * k.factorial * p.factorial) /
          (r.factorial * (D - r).factorial * (T - D).factorial * 2 ^ (j + k) * 2 ^ T) : ℝ) *
        √(2 * 2 ^ s * (h.factorial * i.factorial * q.factorial) /
          (s.factorial * (D - s).factorial * (T - D).factorial * 2 ^ (h + i) * 2 ^ T) : ℝ)) =
      √(Gr D r) * √(Gr D s) * (t.factorial * i.factorial * k.factorial / (T - D).factorial *
        (2 ^ p * 2 ^ q * 2 / (2 ^ t * 2 ^ T * 2 ^ T))) := by
  have e1 : (2 : ℝ) ^ (j + k) = 2 ^ T / 2 ^ p := by
    rw [eq_div_iff (by positivity), ← pow_add]; congr 1; omega
  have e2 : (2 : ℝ) ^ (h + i) = 2 ^ T / 2 ^ q := by
    rw [eq_div_iff (by positivity), ← pow_add]; congr 1; omega
  set Q : ℝ := t.factorial * i.factorial * k.factorial / (T - D).factorial *
        (2 ^ p * 2 ^ q * 2 / (2 ^ t * 2 ^ T * 2 ^ T)) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (Gr_pos D r).le]
  have e3 : √(Gr D r * Gr D s) * Q = √(Gr D r * Gr D s * Q ^ 2) := by
    rw [Real.sqrt_mul (mul_pos (Gr_pos D r) (Gr_pos D s)).le, Real.sqrt_sq hQ0]
  rw [e3]
  congr 1
  rw [e1, e2, hQ, Gr, Gr]
  field_simp

theorem wt_real {D T t i k : ℕ} (hD : D ≤ T) (hT : T ≤ 23) (ht : t ≤ 7) :
    (wt D T t i k : ℝ) = t.factorial * i.factorial * k.factorial / (T - D).factorial *
      (2 / (2 ^ t * 2 ^ T * 2 ^ T)) * (2 ^ 52 * (23 - D).factorial) := by
  have hdvd : (T - D).factorial ∣ (23 - D).factorial := Nat.factorial_dvd_factorial (by omega)
  have e : (2 : ℝ) ^ (53 - t - 2 * T) = 2 ^ 53 / (2 ^ t * 2 ^ T * 2 ^ T) := by
    rw [eq_div_iff (by positivity), ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  rw [wt, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_div hdvd (by positivity : ((T - D).factorial : ℝ) ≠ 0)]
  push_cast
  rw [e]
  field_simp

/-- The rectangle that contains all entries. -/
def S89 : Finset (ℕ × ℕ) := range 8 ×ˢ range 9

/-- The part of an entry in the contraction `Xc`. -/
def ph (D T n k r : ℕ) (x : ℕ × ℕ) : ℝ :=
  if x.1 + x.2 = n then 2 ^ x.1 * (Vc D r T x.1 x.2 k : ℝ) else 0

theorem sum_filter_map {α : Type} (l : List α) (q : α → Bool) (f : α → ℤ) :
    ((l.filter q).map f).sum = (l.map fun e => if q e then f e else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons]
    by_cases h : q a = true
    · simp [h, ih]
    · simp [h, ih]

theorem Xc_eq (R : Row) (hR : R ∈ rows) (D T n k r : ℕ) :
    (Xc R D T n k r : ℝ) = ∑ x ∈ S89, (R.a x.1 x.2 : ℝ) * ph D T n k r x := by
  rw [sum_a R hR S89 (fun p j => ph D T n k r (p, j)), Xc, flt, sum_filter_map, cast_listsum,
    List.map_map]
  refine congrArg List.sum (List.map_congr_left fun e he => ?_)
  have h1 := entries_range R hR e he
  have h2 : (e.1, e.2.1) ∈ S89 := by
    simp only [S89, mem_product, mem_range]; omega
  rw [ite_eq_left h2]
  simp only [Function.comp, ph, beq_iff_eq]
  split_ifs
  · push_cast; ring
  · simp

/-- One term of the four-body matrix, as an integer. -/
theorem term4 (R : Row) (hR : R ∈ rows) {D r s : ℕ} (hr : r ≤ D) (hs : s ≤ D) (x y : ℕ × ℕ) :
    R.al x.1 x.2 * R.al y.1 y.2 *
      (s4 D r x.1 x.2 (y.1 + y.2 - R.t) * s4 D s y.1 y.2 (x.1 + x.2 - R.t)) * Nd D =
    √(Gr D r) * √(Gr D s) * ∑ i ∈ range 9, ∑ k ∈ range 9,
      if D ≤ R.t + i + k then (wt D (R.t + i + k) R.t i k : ℝ) *
        ((R.a x.1 x.2 : ℝ) * ph D (R.t + i + k) (R.t + i) k r x) *
        ((R.a y.1 y.2 : ℝ) * ph D (R.t + i + k) (R.t + k) i s y) else 0 := by
  obtain ⟨p, j⟩ := x
  obtain ⟨q, h⟩ := y
  dsimp only
  by_cases ha : R.a p j = 0
  · simp [Row.al, ha]
  by_cases hb : R.a q h = 0
  · simp [Row.al, hb]
  have h1 := (row_range R hR p j ha).2.2
  have h2 := (row_range R hR q h hb).2.2
  have ht := rows_t R hR
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le h1.1
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h2.1
  rw [Finset.sum_eq_single i, Finset.sum_eq_single k]
  · rw [show p + j - R.t = i by omega, show q + h - R.t = k by omega]
    by_cases hD : D ≤ R.t + i + k
    · rw [ite_eq_left hD, s4_eq hr hD (by omega : p + j + k = _),
        s4_eq hs hD (by omega : q + h + i = _), Row.al, Row.al,
        show p + j - R.t = i by omega, show q + h - R.t = k by omega,
        wt_real hD (by omega) ht]
      simp only [ph, ite_eq_left hi, ite_eq_left hk]
      have h3 := sqrt4 (D := D) (r := r) (s := s) hi hk rfl
      refine Eq.trans ?_ ((congrArg (fun a : ℝ => ((R.a p j : ℝ) / 10 ^ 7) *
        ((R.a q h : ℝ) / 10 ^ 7) * (Vc D r (R.t + i + k) p j k * Vc D s (R.t + i + k) q h i) *
          Nd D * a) h3).trans ?_)
      · ring
      · rw [Nd]; field_simp
    · have h4 : s4 D r p j k = 0 := by
        rw [s4, ite_eq_right (fun h5 => hD (by omega))]
      rw [ite_eq_right hD, h4]; simp
  · intro k' _ hk'
    have : ph D (R.t + i + k') (R.t + k') i s (q, h) = 0 := by
      rw [ph, ite_eq_right (fun h5 => hk' (by dsimp only at h5; omega))]
    rw [this]; simp
  · intro h5; exact absurd (mem_range.2 (by omega)) h5
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun k' _ => ?_
    have : ph D (R.t + i' + k') (R.t + i') k' r (p, j) = 0 := by
      rw [ph, ite_eq_right (fun h5 => hi' (by dsimp only at h5; omega))]
    rw [this]; simp
  · intro h5; exact absurd (mem_range.2 (by omega)) h5

/-- The four-body matrix of one row. -/
theorem row4 (R : Row) (hR : R ∈ rows) {D r s : ℕ} (hr : r ≤ D) (hs : s ≤ D) :
    (∑ p ∈ range 8, ∑ j ∈ range 9, ∑ q ∈ range 8, ∑ h ∈ range 9,
      R.al p j * R.al q h * (s4 D r p j (q + h - R.t) * s4 D s q h (p + j - R.t))) * Nd D =
    √(Gr D r) * √(Gr D s) * ∑ i ∈ range 9, ∑ k ∈ range 9,
      if D ≤ R.t + i + k then (wt D (R.t + i + k) R.t i k : ℝ) *
        (Xc R D (R.t + i + k) (R.t + i) k r : ℝ) * (Xc R D (R.t + i + k) (R.t + k) i s : ℝ)
      else 0 := by
  have h1 : (∑ p ∈ range 8, ∑ j ∈ range 9, ∑ q ∈ range 8, ∑ h ∈ range 9,
      R.al p j * R.al q h * (s4 D r p j (q + h - R.t) * s4 D s q h (p + j - R.t))) =
      ∑ x ∈ S89, ∑ y ∈ S89, R.al x.1 x.2 * R.al y.1 y.2 *
        (s4 D r x.1 x.2 (y.1 + y.2 - R.t) * s4 D s y.1 y.2 (x.1 + x.2 - R.t)) := by
    rw [S89, Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_product]
  rw [h1, Finset.sum_mul]
  simp only [Finset.sum_mul, term4 R hR hr hs, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hD : D ≤ R.t + i + k
  · simp only [ite_eq_left hD]
    rw [Xc_eq R hR, Xc_eq R hR, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  · simp [hD]

/-- The matrix of the four-body comparison, as an integer matrix. -/
theorem C4_eq {D r s : ℕ} (hD : D ≤ 23) (hr : r ∈ odds D) (hs : s ∈ odds D) :
    C4 D r s * Nd D = √(Gr D r) * √(Gr D s) * (mZ D r s : ℝ) := by
  simp only [odds, mem_filter, mem_Icc] at hr hs
  have hE : -E4 D r s * Nd D = √(Gr D r) * √(Gr D s) *
      (((rows.map fun R => ∑ i ∈ range 9, ∑ k ∈ range 9, dl D (R, i, k) r s).sum : ℤ) : ℝ) := by
    rw [E4, neg_neg, cast_listsum, List.map_map, ← List.sum_map_mul_right, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun R hR => ?_)
    rw [row4 R hR hr.1.2 hs.1.2]
    simp only [Function.comp, dl]
    push_cast
    rfl
  have hd : ((if r = 1 ∧ s = 1 then 2 else 0) + (if r = s then eps0 else 0)) * Nd D =
      √(Gr D r) * √(Gr D s) * (((if r = s then (dg D r : ℤ) else 0 : ℤ)) : ℝ) := by
    by_cases h : r = s
    · subst h
      have e : (2 : ℝ) ^ 52 = 2 ^ r * 2 ^ (52 - r) := by rw [← pow_add]; congr 1; omega
      rw [Real.mul_self_sqrt (Gr_pos D r).le, ite_eq_left rfl, ite_eq_left rfl, Nd, dg, Gr, e, eps0]
      by_cases h1 : r = 1
      · simp only [h1, and_self, ite_true]
        push_cast; field_simp; norm_num
      · simp only [h1, and_self, ite_false]
        push_cast; field_simp; norm_num
    · have h1 : ¬ (r = 1 ∧ s = 1) := fun h2 => h (h2.1.trans h2.2.symm)
      simp [h, h1]
  have e : C4 D r s = -E4 D r s +
      ((if r = 1 ∧ s = 1 then 2 else 0) + (if r = s then eps0 else 0)) := by
    rw [C4]; ring
  rw [e, add_mul, hE, hd, mZ]
  push_cast; ring

/-- The part of the wedge coefficient that does not depend on `r`. -/
def om (D : ℕ) (P : ℝ) : ℝ := √(2 / (2 ^ D * 2 ^ D * P))

theorem wterm_eq {D r x y j k : ℕ} (hr : r ≤ D) (hxy : 1 ≤ x + y) (hs : x + y + j + k = D + 1)
    {P : ℝ} (hP : (x.factorial * y.factorial * j.factorial * k.factorial : ℝ) = P) :
    wterm D r x y j k = √(Gr D r) * om D P * wz D r x y j k := by
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le hxy
  have hp1 : x + y - 1 = p := by omega
  have hP0 : 0 < P := by rw [← hP]; positivity
  have h1 := s4_eq (j := j) (k := k) hr le_rfl (by omega : p + j + k = D)
  rw [wterm, pairCoeff, wz, hp1, h1, om]
  have e0 : (2 : ℝ) ^ D = 2 ^ p * 2 ^ (j + k) := by rw [← pow_add]; congr 1; omega
  have hQ0 : (0 : ℝ) ≤ p.factorial * j.factorial * k.factorial := by positivity
  have h2 : √((p.factorial : ℝ) / (2 ^ p * x.factorial * y.factorial)) *
      √(2 * 2 ^ r * (j.factorial * k.factorial * p.factorial) /
        (r.factorial * (D - r).factorial * (D - D).factorial * 2 ^ (j + k) * 2 ^ D)) =
      √(Gr D r) * √(2 / (2 ^ D * 2 ^ D * P)) * (p.factorial * j.factorial * k.factorial) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (Gr_pos D r).le]
    have e3 : √(Gr D r * (2 / (2 ^ D * 2 ^ D * P))) * (p.factorial * j.factorial * k.factorial) =
        √(Gr D r * (2 / (2 ^ D * 2 ^ D * P)) * (p.factorial * j.factorial * k.factorial) ^ 2) := by
      rw [Real.sqrt_mul (mul_pos (Gr_pos D r) (by positivity)).le, Real.sqrt_sq hQ0]
    rw [e3]
    congr 1
    rw [← hP, Gr, e0, Nat.sub_self, Nat.factorial_zero]
    push_cast
    field_simp
  push_cast
  refine Eq.trans ?_ ((congrArg (fun a : ℝ => ((y : ℝ) - x) * Vc D r D p j k * a) h2).trans ?_)
  · ring
  · ring

theorem W4_eq {D r : ℕ} (hr : r ≤ D) {A : ℕ × ℕ × ℕ × ℕ} (hA : A ∈ quads D) :
    W4 D r A = √(Gr D r) *
      om D (A.1.factorial * A.2.1.factorial * A.2.2.1.factorial * A.2.2.2.factorial) *
        Lq D r A.1 A.2.1 A.2.2.1 A.2.2.2 := by
  obtain ⟨x, y, j, k⟩ := A
  simp only [quads, mem_filter, mem_product, mem_range] at hA
  obtain ⟨-, h1, h2, h3, h4⟩ := hA
  dsimp only
  rw [W4, Lq]
  dsimp only
  set P : ℝ := x.factorial * y.factorial * j.factorial * k.factorial with hP
  rw [wterm_eq hr (by omega) (by omega : x + y + j + k = D + 1) (P := P) rfl,
    wterm_eq hr (by omega) (by omega : x + j + y + k = D + 1) (P := P) (by rw [hP]; ring),
    wterm_eq hr (by omega) (by omega : x + k + y + j = D + 1) (P := P) (by rw [hP]; ring),
    wterm_eq hr (by omega) (by omega : y + j + x + k = D + 1) (P := P) (by rw [hP]; ring),
    wterm_eq hr (by omega) (by omega : y + k + x + j = D + 1) (P := P) (by rw [hP]; ring),
    wterm_eq hr (by omega) (by omega : j + k + x + y = D + 1) (P := P) (by rw [hP]; ring)]
  push_cast; ring

/-- The integer vectors on a quadruple. -/
def el (D x y j k r : ℕ) : ℤ :=
  2 ^ r * ((D.factorial / (r.factorial * (D - r).factorial) : ℕ) : ℤ) * Lq D r x y j k

theorem chkK_spec {D : ℕ} (hD : D ≤ 23) (h : chkK D = true) :
    (∀ v ∈ ker D, v.length = (D + 1) / 2) ∧
      ∀ A ∈ quads D, ∀ v ∈ ker D, idot v ((odL D).map (el D A.1 A.2.1 A.2.2.1 A.2.2.2)) = 0 := by
  rw [chkK, Bool.and_eq_true] at h
  refine ⟨fun v hv => by simpa using List.all_eq_true.1 h.1 v hv, ?_⟩
  rintro ⟨x, y, j, k⟩ hA v hv
  simp only [quads, mem_filter, mem_product, mem_range] at hA
  obtain ⟨-, h1, h2, h3, h4⟩ := hA
  have h5 := List.all_eq_true.1 h.2 x (List.mem_range.2 (by omega))
  have h6 := List.all_eq_true.1 h5 y (List.mem_range.2 (by omega))
  have h7 := List.all_eq_true.1 h6 j (List.mem_range.2 (by omega))
  rw [withNat_eq, show D + 1 - (x + y + j) = k by omega, ite_eq_left ⟨h1, h2, h3⟩] at h7
  have h8 := List.all_eq_true.1 h7 v hv
  exact beq_iff_eq.1 h8

theorem el_real {D r : ℕ} (hr : r ≤ D) (x y j k : ℕ) :
    (el D x y j k r : ℝ) = D.factorial * (Gr D r * Lq D r x y j k) := by
  have hdvd : r.factorial * (D - r).factorial ∣ D.factorial :=
    Nat.factorial_mul_factorial_dvd_factorial hr
  have h0 : ((r.factorial * (D - r).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  rw [el, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd h0, Gr]
  push_cast; field_simp

theorem dot_cast (v : List ℤ) (e : ℕ → ℤ) : ∀ rs : List ℕ,
    dot v (rs.map fun r => (e r : ℝ)) = (idot v (rs.map e) : ℤ) := by
  induction v with
  | nil => intro rs; simp [dot, idot]
  | cons a v ih =>
    intro rs
    cases rs with
    | nil => simp [dot, idot]
    | cons r rs => simp [dot, idot, ih rs]

theorem dot_sum {ι : Type} (Q : Finset ι) (v : List ℤ) (F : ℕ → ι → ℝ) (c : ι → ℝ) :
    ∀ rs : List ℕ, dot v (rs.map fun r => ∑ A ∈ Q, F r A * c A) =
      ∑ A ∈ Q, dot v (rs.map fun r => F r A) * c A := by
  induction v with
  | nil => intro rs; simp [dot]
  | cons a v ih =>
    intro rs
    cases rs with
    | nil => simp [dot]
    | cons r rs =>
      simp only [List.map_cons, dot, ih rs, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun A _ => by ring

/-- The reduction of the four-body comparison to the two integer checks. -/
theorem cert4_of_checks {D : ℕ} (hD : D ≤ 23) (hP : chkP D = true) (hK : chkK D = true)
    (y : ℕ × ℕ × ℕ × ℕ → ℝ) :
    0 ≤ ∑ r ∈ odds D, ∑ s ∈ odds D, C4 D r s *
      ((∑ A ∈ quads D, W4 D r A * y A) * ∑ A ∈ quads D, W4 D s A * y A) := by
  obtain ⟨hl, hk⟩ := chkK_spec hD hK
  set c : ℕ × ℕ × ℕ × ℕ → ℝ := fun A =>
    om D (A.1.factorial * A.2.1.factorial * A.2.2.1.factorial * A.2.2.2.factorial) * y A with hc
  set w : ℕ → ℝ := fun r => ∑ A ∈ quads D,
    (el D A.1 A.2.1 A.2.2.1 A.2.2.2 r : ℝ) * c A with hw
  have hrD : ∀ r ∈ odds D, r ≤ D := fun r hr => by
    simp only [odds, mem_filter, mem_Icc] at hr; exact hr.1.2
  have h1 : ∀ r ∈ odds D, √(Gr D r) * ∑ A ∈ quads D, W4 D r A * y A = w r / D.factorial := by
    intro r hr
    rw [hw, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [W4_eq (hrD r hr) hA, el_real (hrD r hr)]
    have h2 := Real.mul_self_sqrt (Gr_pos D r).le
    generalize √(Gr D r) = q at h2 ⊢
    rw [← h2, hc]
    field_simp
  have h2 : ∀ v ∈ ker D, dot v ((odL D).map w) = 0 := by
    intro v hv
    rw [hw, dot_sum]
    refine Finset.sum_eq_zero fun A hA => ?_
    rw [dot_cast, hk A hA v hv]; simp
  have h3 := form_nonneg hP hl w h2
  have h4 : (∑ r ∈ odds D, ∑ s ∈ odds D, C4 D r s *
      ((∑ A ∈ quads D, W4 D r A * y A) * ∑ A ∈ quads D, W4 D s A * y A)) *
        (Nd D * (D.factorial : ℝ) ^ 2) =
      ∑ r ∈ odds D, ∑ s ∈ odds D, (mZ D r s : ℝ) * (w r * w s) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs => ?_
    have h5 := C4_eq hD hr hs
    have h6 := h1 r hr
    have h7 := h1 s hs
    rw [eq_div_iff (by positivity)] at h6 h7
    rw [← h6, ← h7]
    generalize (∑ A ∈ quads D, W4 D r A * y A) = a at *
    generalize (∑ A ∈ quads D, W4 D s A * y A) = b at *
    calc _ = (C4 D r s * Nd D) * (a * b * (D.factorial : ℝ) ^ 2) := by ring
      _ = _ := by rw [h5]; ring
  rw [← h4] at h3
  exact nonneg_of_mul_nonneg_left h3 (mul_pos (Nd_pos D) (by positivity))

/-! ### The integer checks -/

theorem chkP_5 : chkP 5 = true := by decide +kernel

theorem chkP_6 : chkP 6 = true := by decide +kernel

theorem chkP_7 : chkP 7 = true := by decide +kernel

theorem chkP_8 : chkP 8 = true := by decide +kernel

theorem chkP_9 : chkP 9 = true := by decide +kernel

theorem chkP_10 : chkP 10 = true := by decide +kernel

theorem chkP_11 : chkP 11 = true := by decide +kernel

theorem chkP_12 : chkP 12 = true := by decide +kernel

theorem chkP_13 : chkP 13 = true := by decide +kernel

theorem chkP_14 : chkP 14 = true := by decide +kernel

theorem chkP_15 : chkP 15 = true := by decide +kernel

theorem chkP_16 : chkP 16 = true := by decide +kernel

theorem chkP_17 : chkP 17 = true := by decide +kernel

theorem chkP_18 : chkP 18 = true := by decide +kernel

theorem chkP_19 : chkP 19 = true := by decide +kernel

theorem chkP_20 : chkP 20 = true := by decide +kernel

theorem chkP_21 : chkP 21 = true := by decide +kernel

theorem chkP_22 : chkP 22 = true := by decide +kernel

theorem chkP_23 : chkP 23 = true := by decide +kernel

theorem chkK_5 : chkK 5 = true := by decide +kernel

theorem chkK_6 : chkK 6 = true := by decide +kernel

theorem chkK_7 : chkK 7 = true := by decide +kernel

theorem chkK_8 : chkK 8 = true := by decide +kernel

theorem chkK_9 : chkK 9 = true := by decide +kernel

theorem chkK_10 : chkK 10 = true := by decide +kernel

theorem chkK_11 : chkK 11 = true := by decide +kernel

theorem chkK_12 : chkK 12 = true := by decide +kernel

theorem chkK_13 : chkK 13 = true := by decide +kernel

theorem chkK_14 : chkK 14 = true := by decide +kernel

theorem chkK_15 : chkK 15 = true := by decide +kernel

theorem chkK_16 : chkK 16 = true := by decide +kernel

theorem chkK_17 : chkK 17 = true := by decide +kernel

theorem chkK_18 : chkK 18 = true := by decide +kernel

theorem chkK_19 : chkK 19 = true := by decide +kernel

theorem chkK_20 : chkK 20 = true := by decide +kernel

theorem chkK_21 : chkK 21 = true := by decide +kernel

theorem chkK_22 : chkK 22 = true := by decide +kernel

theorem chkK_23 : chkK 23 = true := by decide +kernel

/-- There are no quadruples below relative level five. -/
theorem quads_small {D : ℕ} (hD : D < 5) : quads D = ∅ := by
  rw [quads, Finset.filter_eq_empty_iff]
  rintro ⟨x, y, j, k⟩ _ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  omega

end Arith

/-- The four-body comparison, on the wedged vectors. -/
theorem cert4 {D : ℕ} (hD : D ∈ Icc 1 23) (y : ℕ × ℕ × ℕ × ℕ → ℝ) :
    0 ≤ ∑ r ∈ odds D, ∑ s ∈ odds D, C4 D r s *
      ((∑ A ∈ quads D, W4 D r A * y A) * ∑ A ∈ quads D, W4 D s A * y A) := by
  have h23 : D ≤ 23 := (mem_Icc.1 hD).2
  rcases Nat.lt_or_ge D 5 with h5 | h5
  · simp [Arith.quads_small h5]
  · interval_cases D
    · exact Arith.cert4_of_checks h23 Arith.chkP_5 Arith.chkK_5 y
    · exact Arith.cert4_of_checks h23 Arith.chkP_6 Arith.chkK_6 y
    · exact Arith.cert4_of_checks h23 Arith.chkP_7 Arith.chkK_7 y
    · exact Arith.cert4_of_checks h23 Arith.chkP_8 Arith.chkK_8 y
    · exact Arith.cert4_of_checks h23 Arith.chkP_9 Arith.chkK_9 y
    · exact Arith.cert4_of_checks h23 Arith.chkP_10 Arith.chkK_10 y
    · exact Arith.cert4_of_checks h23 Arith.chkP_11 Arith.chkK_11 y
    · exact Arith.cert4_of_checks h23 Arith.chkP_12 Arith.chkK_12 y
    · exact Arith.cert4_of_checks h23 Arith.chkP_13 Arith.chkK_13 y
    · exact Arith.cert4_of_checks h23 Arith.chkP_14 Arith.chkK_14 y
    · exact Arith.cert4_of_checks h23 Arith.chkP_15 Arith.chkK_15 y
    · exact Arith.cert4_of_checks h23 Arith.chkP_16 Arith.chkK_16 y
    · exact Arith.cert4_of_checks h23 Arith.chkP_17 Arith.chkK_17 y
    · exact Arith.cert4_of_checks h23 Arith.chkP_18 Arith.chkK_18 y
    · exact Arith.cert4_of_checks h23 Arith.chkP_19 Arith.chkK_19 y
    · exact Arith.cert4_of_checks h23 Arith.chkP_20 Arith.chkK_20 y
    · exact Arith.cert4_of_checks h23 Arith.chkP_21 Arith.chkK_21 y
    · exact Arith.cert4_of_checks h23 Arith.chkP_22 Arith.chkK_22 y
    · exact Arith.cert4_of_checks h23 Arith.chkP_23 Arith.chkK_23 y

/-- The tail of the three-body coefficients. -/
theorem tail_sum (J : ℕ) :
    ∑ z ∈ (Icc 16 J).filter Odd, 3 / 2 * ((z : ℝ) + 1) * ((3 * z - 1) * (1 / 2) ^ z) ≤ 61 / 4096 := by
  set f : ℕ → ℝ := fun z => 3 / 2 * ((z : ℝ) + 1) * ((3 * z - 1) * (1 / 2) ^ z) with hf
  have h1 : ∀ n : ℕ, ∑ m ∈ range n, f (17 + 2 * m) =
      61 / 4096 - (1 / 4) ^ n * (12 * n ^ 2 + 216 * n + 976) * (1 / 65536) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [hf]
      rw [pow_add, pow_mul, pow_succ]
      push_cast
      ring
  have h2 : (Icc 16 J).filter Odd ⊆ (range J).image (fun m => 17 + 2 * m) := by
    intro z hz
    simp only [mem_filter, mem_Icc, mem_image, mem_range] at hz ⊢
    obtain ⟨⟨hz1, hz2⟩, k, hk⟩ := hz
    exact ⟨k - 8, by omega, by omega⟩
  have h3 : ∀ z ∈ (range J).image (fun m => 17 + 2 * m), 0 ≤ f z := by
    intro z hz
    simp only [mem_image, mem_range] at hz
    obtain ⟨m, _, rfl⟩ := hz
    simp only [hf]
    push_cast
    have : (0 : ℝ) ≤ 3 * (17 + 2 * (m : ℝ)) - 1 := by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    positivity
  calc _ ≤ ∑ z ∈ (range J).image (fun m => 17 + 2 * m), f z :=
        Finset.sum_le_sum_of_subset_of_nonneg h2 fun z hz _ => h3 z hz
    _ = ∑ m ∈ range J, f (17 + 2 * m) := Finset.sum_image fun a _ b _ h => by omega
    _ ≤ _ := by
        rw [h1]
        have : (0 : ℝ) ≤ (1 / 4) ^ J * (12 * J ^ 2 + 216 * J + 976) * (1 / 65536) := by positivity
        linarith

/-- The number of triples. -/
theorem triple_count : ∑ D ∈ Icc 1 23, (D + 1) ^ 2 / 4 = 1222 := by
  decide +kernel

/-- The final constant. -/
theorem final_const : (1 : ℝ) / 25 < 1 - eta - 61 / 4096 - 1222 * eps0 := by
  rw [eta_eq, eps0]; norm_num

end LaughlinGap
