-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LaughlinGap.Setup

@[expose] public section

/-!
# Coefficients

Coupling coefficients of planar oscillators, the seven rows of the finite comparison, and the finite
matrices built from them. The rows are those of Appendix A.1 of "A Fock-space inequality and the
Laughlin spectral gap" (September 24, 2026).
-/

open Finset

noncomputable section

namespace LaughlinGap

open Polynomial in
/-- The coefficient of `X^p Y^(T-p) / √(p! (T-p)!)` in
`(u X - v Y)^z (v X + u Y)^(T-z) / √(z! (T-z)!)`, for `u² + v² = 1`. -/
def coup (u v : ℝ) (z T p : ℕ) : ℝ :=
  if z ≤ T ∧ p ≤ T then
    √((p.factorial * (T - p).factorial : ℝ) / (z.factorial * (T - z).factorial)) *
      ((C u * X - C v) ^ z * (C v * X + C u) ^ (T - z)).coeff p
  else 0

/-- Coupling of a pair vector (level `p`) and an electron (level `T - p`): relative level `z`. -/
def s3 (z T p : ℕ) : ℝ := coup (1 / √3) √(2 / 3) z T p

/-- Coupling of two equal charges. -/
def s2 (z T p : ℕ) : ℝ := coup (1 / √2) (1 / √2) z T p

/-- Coefficient of `v p ⊗ (u j ∧ u k)` in the four-body vector with total level `T = p + j + k`,
relative level `D` and electron pair level `r`. -/
def s4 (D r p j k : ℕ) : ℝ :=
  if r ≤ D ∧ r ≤ j + k ∧ D ≤ p + j + k then
    √2 * s2 r (j + k) j * s2 (D - r) (p + j + k - r) p
  else 0

/-- The planar three-body coefficient of relative level `z`. -/
def q3 (z : ℕ) : ℝ := (3 * z - 1) * (-1 / 2) ^ z

/-- A row of the comparison operator: a shift `t`, an integer `l`, and integers `a p j`. -/
structure Row where
  t : ℕ
  l : ℤ
  entries : List (ℕ × ℕ × ℤ)

/-- the integer entry at `(p, j)`, zero if it is not listed -/
def Row.a (R : Row) (p j : ℕ) : ℤ :=
  match R.entries.find? (fun e => e.1 == p && e.2.1 == j) with
  | some e => e.2.2
  | none => 0

/-- the coefficient `λ = l / 10^7` -/
def Row.lam (R : Row) : ℝ := (R.l : ℝ) / 10 ^ 7

/-- the coefficient `α p j` in the oscillator normalization -/
def Row.al (R : Row) (p j : ℕ) : ℝ :=
  (R.a p j : ℝ) / 10 ^ 7 *
    √(2 ^ p * R.t.factorial * (p + j - R.t).factorial / (2 ^ R.t * p.factorial * j.factorial))

/-- The seven rows. -/
def rows : List Row := [
  ⟨0, 7181518, [
    (0, 5, -849651), (0, 7, -2958744), (1, 5, 751659), (1, 6, -43084), (1, 7, -146216),
    (3, 2, 720949), (3, 5, -127514), (4, 2, 222437), (4, 3, -262822), (5, 3, -117700),
    (6, 1, -55024), (7, 1, -166049)]⟩,
  ⟨1, -112991, [
    (0, 5, 142772), (0, 6, -142342), (0, 7, 527055), (0, 8, 50742), (1, 6, 197917),
    (1, 8, -18343), (2, 4, 5764), (2, 7, -21183), (3, 2, 75832), (3, 5, -6115),
    (4, 5, 2660), (5, 3, -9455), (6, 1, -27091), (6, 3, -3494), (7, 1, 479),
    (7, 2, -15331)]⟩,
  ⟨1, -4247311, [
    (0, 5, -12207250), (0, 6, -14064191), (0, 7, -14063663), (0, 8, -15662679),
    (1, 6, 483831), (1, 8, 3987214), (2, 4, -814558), (2, 7, 888887), (3, 2, 966462),
    (3, 5, 145978), (4, 5, -171722), (5, 3, 34350), (6, 1, 389319), (6, 3, 97603),
    (7, 1, 412447), (7, 2, -53786)]⟩,
  ⟨2, 3438746, [
    (1, 4, 6689266), (1, 5, 6620205), (1, 6, 6625065), (1, 7, 4969272),
    (1, 8, 4878238), (2, 7, -1387380), (3, 6, -586188), (3, 7, 344087),
    (4, 2, -1120634), (4, 5, -318530), (4, 6, 559169), (5, 5, 157455), (6, 1, 1207103),
    (6, 3, 211617), (6, 4, 33240), (7, 1, 577001), (7, 3, -142578)]⟩,
  ⟨5, -98645, [
    (0, 5, -2719776), (0, 8, -8519913), (1, 4, -949523), (1, 7, -1952105),
    (1, 8, -1562606), (2, 8, -8919966), (3, 2, 248826), (3, 5, -1017623),
    (3, 7, 3656005), (3, 8, -2081871), (4, 2, -33163), (4, 3, -305905), (4, 6, 35677),
    (4, 7, -1320749), (4, 8, -1040378), (5, 3, 502094), (5, 5, 1060633),
    (5, 8, -998003), (6, 1, -113617), (6, 3, 184919), (6, 4, 209239), (6, 5, -68198),
    (6, 7, -266297), (7, 2, -606696), (7, 3, -563620), (7, 4, 437345), (7, 6, -432189)]⟩,
  ⟨5, -3160276, [
    (0, 5, -1698129), (0, 8, 10575875), (1, 4, -252576), (1, 7, -8002616),
    (1, 8, 22592844), (2, 8, 7370640), (3, 2, 289294), (3, 5, 1400647),
    (3, 7, 1987740), (3, 8, 4030699), (4, 2, -1731401), (4, 3, -1034062),
    (4, 6, -1106371), (4, 7, -1257051), (4, 8, 1461735), (5, 3, 1408149),
    (5, 5, 1136847), (5, 8, 1878501), (6, 1, -2838516), (6, 3, -734099),
    (6, 4, 1062416), (6, 5, 11745), (6, 7, 611312), (7, 2, -480776), (7, 3, 20459),
    (7, 4, 316925), (7, 6, 37092)]⟩,
  ⟨7, 1441784, [
    (0, 7, 3441286), (0, 8, -6097155), (3, 7, -1002399), (4, 7, -251321),
    (5, 8, 1143225), (6, 6, -17397), (7, 1, -1007464), (7, 3, -662286),
    (7, 6, -344621), (7, 8, -1115284)]⟩
]

/-- `∑ λ²` over the rows. -/
def eta : ℝ := (rows.map fun R => R.lam ^ 2).sum

/-- the allowance `3 / 10^6` -/
def eps0 : ℝ := 3 / 10 ^ 6

/-- `∑ α p j · s3 z T p` over `p + j = T` -/
def Row.X (R : Row) (z T : ℕ) : ℝ := ∑ p ∈ range (T + 1), R.al p (T - p) * s3 z T p

/-- The three-body traces of the comparison operator. -/
def e3 (z : ℕ) : ℝ := (rows.map fun R =>
  ∑ T ∈ range 16, (2 * R.lam * s3 z T R.t * R.X z T + R.X z T ^ 2)).sum

/-- The four-body matrices of the comparison operator. -/
def E4 (D r s : ℕ) : ℝ := -(rows.map fun R =>
  ∑ p ∈ range 8, ∑ j ∈ range 9, ∑ q ∈ range 8, ∑ h ∈ range 9,
    R.al p j * R.al q h * (s4 D r p j (q + h - R.t) * s4 D s q h (p + j - R.t))).sum

/-- The pair levels `r` at relative level `D`: the odd numbers in `[1, D]`. -/
def odds (D : ℕ) : Finset ℕ := (Icc 1 D).filter Odd

/-- Increasing quadruples with sum `D + 1`. -/
def quads (D : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (range (D + 2) ×ˢ range (D + 2) ×ˢ range (D + 2) ×ˢ range (D + 2)).filter fun A =>
    A.1 < A.2.1 ∧ A.2.1 < A.2.2.1 ∧ A.2.2.1 < A.2.2.2 ∧ A.1 + A.2.1 + A.2.2.1 + A.2.2.2 = D + 1

/-- One term of the wedge of `v p` with `u j ∧ u k`, on `u x ∧ u y ∧ u j ∧ u k`. -/
def wterm (D r x y j k : ℕ) : ℝ := pairCoeff (x + y - 1) x y * s4 D r (x + y - 1) j k

/-- Coefficient of the wedge of the increasing quadruple `A` in the wedged four-body vector. -/
def W4 (D r : ℕ) (A : ℕ × ℕ × ℕ × ℕ) : ℝ :=
  wterm D r A.1 A.2.1 A.2.2.1 A.2.2.2 - wterm D r A.1 A.2.2.1 A.2.1 A.2.2.2 +
  wterm D r A.1 A.2.2.2 A.2.1 A.2.2.1 + wterm D r A.2.1 A.2.2.1 A.1 A.2.2.2 -
  wterm D r A.2.1 A.2.2.2 A.1 A.2.2.1 + wterm D r A.2.2.1 A.2.2.2 A.1 A.2.1

/-- The matrix `2 χ - E + ε₀`. -/
def C4 (D r s : ℕ) : ℝ :=
  (if r = 1 ∧ s = 1 then 2 else 0) - E4 D r s + (if r = s then eps0 else 0)

end LaughlinGap
