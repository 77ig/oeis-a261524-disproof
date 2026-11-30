/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 or MIT license; see LICENSE.
SPDX-License-Identifier: MIT
-/
module
public import Init

/-!
# Disproof of Jianing Song's Conjecture on OEIS A261524

For integers `d ≥ 1` and `p ≥ 2`, the Zsigmondy number `Zs(d, p, 1)` (OEIS A323748) is
the largest divisor of `p^d - 1` coprime to `p^j - 1` for every `1 ≤ j < d`.

On October 13, 2023, Jianing Song conjectured on OEIS A261524 that for every positive
integer `d`, the polynomials `X^(Zs(d, 2, 1)) - 1` and `(X + 1)^(Zs(d, 2, 1)) - 1` share
a divisor of degree `> 1` in `𝔽_2[X]` if and only if `d` is odd and `d ∉ {1, 15, 21}`.

This file states the negation of that conjecture. The counterexample is `d = 2`:
`Zs(2, 2, 1) = 3`, and the degree-2 polynomial `X^2 + X + 1` divides both `X^3 - 1`
and `(X + 1)^3 - 1` in `𝔽_2[X]`, even though `2` is even.
-/

namespace SongA261524

/-! ### Zsigmondy Numbers -/

/-- Product of `p^j - 1` for `1 ≤ j ≤ k`. -/
@[expose] public def prodEarlier (p : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => prodEarlier p k * (p ^ (k + 1) - 1)

/-- The Zsigmondy number `Zs(d, p, 1)` (OEIS A323748): for `d ≥ 1` and `p ≥ 2`,
the largest divisor of `p^d - 1` coprime to `p^j - 1` for all `1 ≤ j < d`. -/
@[expose] public def zsig (d p : Nat) : Nat :=
  let W := p ^ d - 1
  let earlier := prodEarlier p (d - 1)
  W / Nat.gcd W (earlier ^ (W + 1))

/-! ### Univariate Polynomials over `ℤ/pℤ` -/

/-- Univariate polynomials over `ℤ/pℤ`, represented as lists of coefficients in
ascending degree order (`[a₀, a₁, …, aₖ]` represents `∑ᵢ aᵢ Xⁱ`). -/
public abbrev PolyMod (_p : Nat) : Type := List Nat

/-- Canonical form of a polynomial modulo `p`: reduces every coefficient modulo `p`
and strips trailing zero coefficients. -/
@[expose] public def polyNorm (p : Nat) : PolyMod p → PolyMod p
  | [] => []
  | a :: as =>
    match polyNorm p as, a % p with
    | [], 0 => []
    | as', a' => a' :: as'

/-- Raw coefficient-wise addition of polynomials prior to reduction modulo `p`. -/
@[expose] public def polyAddRaw : List Nat → List Nat → List Nat
  | [], g => g
  | f, [] => f
  | a :: fs, b :: gs => (a + b) :: polyAddRaw fs gs

/-- Addition of polynomials in `(ℤ/pℤ)[X]`. -/
@[expose] public def polyAdd (p : Nat) (f g : PolyMod p) : PolyMod p :=
  polyNorm p (polyAddRaw f g)

/-- Additive inverse of a polynomial in `(ℤ/pℤ)[X]`. -/
@[expose] public def polyNeg (p : Nat) (f : PolyMod p) : PolyMod p :=
  polyNorm p (f.map (fun a => (p - a % p) % p))

/-- Subtraction of polynomials in `(ℤ/pℤ)[X]`. -/
@[expose] public def polySub (p : Nat) (f g : PolyMod p) : PolyMod p :=
  polyAdd p f (polyNeg p g)

/-- Raw Cauchy product of polynomials prior to reduction modulo `p`. -/
@[expose] public def polyMulRaw : List Nat → List Nat → List Nat
  | [], _ => []
  | a :: fs, g => polyAddRaw (g.map (fun b => a * b)) (0 :: polyMulRaw fs g)

/-- Multiplication of polynomials in `(ℤ/pℤ)[X]`. -/
@[expose] public def polyMul (p : Nat) (f g : PolyMod p) : PolyMod p :=
  polyNorm p (polyMulRaw f g)

/-- Constant polynomial `c` in `(ℤ/pℤ)[X]`. -/
@[expose] public def polyC (p c : Nat) : PolyMod p :=
  polyNorm p [c]

/-- The indeterminate `X` in `(ℤ/pℤ)[X]`. -/
@[expose] public def polyX (p : Nat) : PolyMod p :=
  polyNorm p [0, 1]

/-- Power `f^n` of a polynomial in `(ℤ/pℤ)[X]`. -/
@[expose] public def polyPow (p : Nat) (f : PolyMod p) : Nat → PolyMod p
  | 0 => polyC p 1
  | n + 1 => polyMul p (polyPow p f n) f

/-- Degree of a polynomial in `(ℤ/pℤ)[X]` (`0` for constants and the zero polynomial). -/
@[expose] public def polyDeg (p : Nat) (f : PolyMod p) : Nat :=
  (polyNorm p f).length - 1

/-- Equality of polynomials in `(ℤ/pℤ)[X]`. -/
@[expose] public def polyEqMod (p : Nat) (f g : PolyMod p) : Prop :=
  polyNorm p f = polyNorm p g

/-- Divisibility `f ∣ g` in `(ℤ/pℤ)[X]`. -/
@[expose] public def DvdMod (p : Nat) (f g : PolyMod p) : Prop :=
  ∃ q : PolyMod p, polyEqMod p g (polyMul p f q)

/-- `HasCommonDivisorGt p m t` asserts that `X^m - 1` and `(X + 1)^m - 1` share a
nonzero common divisor of degree strictly greater than `t` in `(ℤ/pℤ)[X]`. -/
@[expose] public def HasCommonDivisorGt (p m t : Nat) : Prop :=
  ∃ f : PolyMod p,
    polyNorm p f ≠ [] ∧
    t < polyDeg p f ∧
    DvdMod p f (polySub p (polyPow p (polyX p) m) (polyC p 1)) ∧
    DvdMod p f (polySub p (polyPow p (polyAdd p (polyX p) (polyC p 1)) m) (polyC p 1))

/-! ### Main Theorem -/

/-- Disproof of Jianing Song's 2023 conjecture on OEIS A261524. -/
public theorem song_a261524_disproof :
    ¬ (∀ d : Nat, 0 < d →
        (HasCommonDivisorGt 2 (zsig d 2) 1 ↔ d % 2 = 1 ∧ d ≠ 1 ∧ d ≠ 15 ∧ d ≠ 21)) := by
  sorry

end SongA261524
