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

This file proves the negation of that conjecture via the counterexample `d = 2`:
`Zs(2, 2, 1) = 3`, and the degree-2 polynomial `X^2 + X + 1` divides both `X^3 - 1`
and `(X + 1)^3 - 1` in `𝔽_2[X]`, even though `2` is even.

It also includes private soundness theorems certifying that `zsig d p` satisfies the
universal property of `Zs(d, p, 1)` for all `d ≥ 1, p ≥ 2`, and that the polynomial
operations faithfully implement arithmetic in `(ℤ/pℤ)[X]`.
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

/-! ### Private Specification Verification for `zsig` and `PolyMod` -/

private theorem zsig_dvd (d p : Nat) : zsig d p ∣ p ^ d - 1 := by
  unfold zsig
  exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

private theorem dvd_prodEarlier (p j k : Nat) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    p ^ j - 1 ∣ prodEarlier p k := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold prodEarlier
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · exact Nat.dvd_mul_left _ _
    · exact Nat.dvd_trans (ih (Nat.lt_succ_iff.mp hlt)) (Nat.dvd_mul_right _ _)

private theorem lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

private theorem pow_le_pow_left_of_le {a b : Nat} (h : a ≤ b) (n : Nat) :
    a ^ n ≤ b ^ n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ n ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

private theorem pow_dvd_pow_of_dvd {a b : Nat} (h : a ∣ b) (n : Nat) :
    a ^ n ∣ b ^ n := by
  induction n with
  | zero => exact Nat.dvd_refl 1
  | succ n ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_dvd_mul ih h

private theorem pow_dvd_pow_of_le {a m n : Nat} (h : m ≤ n) :
    a ^ m ∣ a ^ n := by
  refine ⟨a ^ (n - m), ?_⟩
  rw [← Nat.pow_add, Nat.add_sub_of_le h]

private theorem exists_min_dvd_aux (n : Nat) :
    ∀ c, c ≤ n → 1 < c → ∃ q, 1 < q ∧ q ∣ c ∧ ∀ m, 1 < m → m < q → ¬ m ∣ q := by
  induction n with
  | zero => intro c hle hc; omega
  | succ n ih =>
    intro c hle hc
    by_cases hdiv : ∃ m, m < c ∧ 1 < m ∧ m ∣ c
    · rcases hdiv with ⟨m, hmc, hm1, hmdvd⟩
      have hmn : m ≤ n := by omega
      rcases ih m hmn hm1 with ⟨q, hq1, hqmdvd, hqmin⟩
      exact ⟨q, hq1, Nat.dvd_trans hqmdvd hmdvd, hqmin⟩
    · refine ⟨c, hc, Nat.dvd_refl c, ?_⟩
      intro m hm1 hmc hmdvd
      exact hdiv ⟨m, hmc, hm1, hmdvd⟩

private theorem factor_out_pow (q : Nat) (hq : 1 < q) (n : Nat) :
    ∀ g, g ≤ n → 0 < g → ∃ a r, g = q ^ a * r ∧ ¬ q ∣ r := by
  induction n with
  | zero => intro g hle hg; omega
  | succ n ih =>
    intro g hle hg
    by_cases hqdvd : q ∣ g
    · rcases hqdvd with ⟨g', rfl⟩
      have hg'pos : 0 < g' := by
        rcases Nat.eq_zero_or_pos g' with rfl | hpos
        · simp at hg
        · exact hpos
      have hg'lt : g' < q * g' := by
        have h2 : 2 * g' ≤ q * g' := Nat.mul_le_mul_right g' hq
        omega
      have hg'n : g' ≤ n := by omega
      rcases ih g' hg'n hg'pos with ⟨a, r, hEq, hndvd⟩
      refine ⟨a + 1, r, ?_, hndvd⟩
      rw [hEq, Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm]
    · exact ⟨0, g, by simp, hqdvd⟩

private theorem gcd_eq_one_of_min_dvd {q r : Nat}
    (hq1 : 1 < q) (hqmin : ∀ m, 1 < m → m < q → ¬ m ∣ q) (hndvd : ¬ q ∣ r) :
    Nat.gcd q r = 1 := by
  have ht_dvd_q : Nat.gcd q r ∣ q := Nat.gcd_dvd_left q r
  have ht_dvd_r : Nat.gcd q r ∣ r := Nat.gcd_dvd_right q r
  have ht_le_q : Nat.gcd q r ≤ q := Nat.le_of_dvd (by omega) ht_dvd_q
  have ht_ne_q : Nat.gcd q r ≠ q := by
    intro hEq
    rw [hEq] at ht_dvd_r
    exact hndvd ht_dvd_r
  have ht_ne_zero : Nat.gcd q r ≠ 0 := by
    intro hEq
    have := Nat.gcd_eq_zero_iff.mp hEq
    omega
  have ht_not_gt_one : ¬ (1 < Nat.gcd q r) := by
    intro hgt
    exact hqmin (Nat.gcd q r) hgt (by omega) ht_dvd_q
  omega

private theorem gcd_div_gcd_pow_eq_one (W E : Nat) (hW : 0 < W) :
    Nat.gcd (W / Nat.gcd W (E ^ (W + 1))) E = 1 := by
  let g := Nat.gcd W (E ^ (W + 1))
  let z := W / g
  have hg_dvd_W : g ∣ W := Nat.gcd_dvd_left W (E ^ (W + 1))
  have hg_dvd_Epow : g ∣ E ^ (W + 1) := Nat.gcd_dvd_right W (E ^ (W + 1))
  have hzg : z * g = W := Nat.div_mul_cancel hg_dvd_W
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_W hW
  have hz_pos : 0 < z := by
    rcases Nat.eq_zero_or_pos z with h0 | hpos
    · rw [h0, Nat.zero_mul] at hzg; omega
    · exact hpos
  let c := Nat.gcd z E
  have hc_pos : 0 < c := by
    by_cases h0 : c = 0
    · have := (Nat.gcd_eq_zero_iff.mp h0).1
      omega
    · omega
  by_cases hc_one : c = 1
  · exact hc_one
  · exfalso
    have hc_gt_one : 1 < c := by omega
    rcases exists_min_dvd_aux c c (Nat.le_refl c) hc_gt_one with ⟨q, hq1, hq_dvd_c, hq_min⟩
    have hq_dvd_z : q ∣ z := Nat.dvd_trans hq_dvd_c (Nat.gcd_dvd_left z E)
    have hq_dvd_E : q ∣ E := Nat.dvd_trans hq_dvd_c (Nat.gcd_dvd_right z E)
    rcases factor_out_pow q hq1 g g (Nat.le_refl g) hg_pos with ⟨a, r, hg_eq, hq_ndvd_r⟩
    have hr_pos : 0 < r := by
      rcases Nat.eq_zero_or_pos r with rfl | hpos
      · rw [Nat.mul_zero] at hg_eq; omega
      · exact hpos
    have hg_le_W : g ≤ W := Nat.le_of_dvd hW hg_dvd_W
    have hqa_le_W : q ^ a ≤ W := by
      have h1 : q ^ a ≤ q ^ a * r := Nat.le_mul_of_pos_right (q ^ a) hr_pos
      omega
    have ha_lt_W : a < W := by
      have h1 : a < 2 ^ a := lt_two_pow a
      have h2 : 2 ^ a ≤ q ^ a := pow_le_pow_left_of_le hq1 a
      omega
    have hqa1_dvd_Epow : q ^ (a + 1) ∣ E ^ (W + 1) :=
      Nat.dvd_trans (pow_dvd_pow_of_dvd hq_dvd_E (a + 1))
        (pow_dvd_pow_of_le (by omega : a + 1 ≤ W + 1))
    have hr_dvd_Epow : r ∣ E ^ (W + 1) := by
      refine Nat.dvd_trans ⟨q ^ a, ?_⟩ hg_dvd_Epow
      rw [Nat.mul_comm, hg_eq]
    have hcop_qr : Nat.Coprime q r := gcd_eq_one_of_min_dvd hq1 hq_min hq_ndvd_r
    have hcop_qa1_r : Nat.Coprime (q ^ (a + 1)) r := hcop_qr.pow_left (a + 1)
    have hqg_dvd_Epow : q * g ∣ E ^ (W + 1) := by
      have h1 : q ^ (a + 1) * r ∣ E ^ (W + 1) :=
        hcop_qa1_r.mul_dvd_of_dvd_of_dvd hqa1_dvd_Epow hr_dvd_Epow
      have h2 : q ^ (a + 1) * r = q * g := by
        rw [hg_eq, Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm]
      rwa [h2] at h1
    have hqg_dvd_W : q * g ∣ W := by
      rw [← hzg]
      exact Nat.mul_dvd_mul_right hq_dvd_z g
    have hqg_dvd_g : q * g ∣ g := Nat.dvd_gcd hqg_dvd_W hqg_dvd_Epow
    have hqg_le_g : q * g ≤ g := Nat.le_of_dvd hg_pos hqg_dvd_g
    have h2g_le_qg : 2 * g ≤ q * g := Nat.mul_le_mul_right g hq1
    omega

private theorem zsig_coprime (d p j : Nat) (hd : 0 < d) (hp : 1 < p)
    (hj1 : 1 ≤ j) (hjd : j < d) :
    Nat.gcd (zsig d p) (p ^ j - 1) = 1 := by
  have hp_pow : 1 < p ^ d := by
    have h1 : 2 ^ d ≤ p ^ d := pow_le_pow_left_of_le hp d
    have h2 : d < 2 ^ d := lt_two_pow d
    omega
  have hW : 0 < p ^ d - 1 := by omega
  have hcop_earlier : Nat.Coprime (zsig d p) (prodEarlier p (d - 1)) :=
    gcd_div_gcd_pow_eq_one (p ^ d - 1) (prodEarlier p (d - 1)) hW
  have hdvd : p ^ j - 1 ∣ prodEarlier p (d - 1) :=
    dvd_prodEarlier p j (d - 1) hj1 (by omega)
  exact hcop_earlier.coprime_dvd_right hdvd

private theorem zsig_greatest (d p k : Nat) (hk : k ∣ p ^ d - 1)
    (hcop : ∀ j, 1 ≤ j → j < d → Nat.gcd k (p ^ j - 1) = 1) :
    k ∣ zsig d p := by
  have hcop_prod : ∀ m, m < d → Nat.Coprime k (prodEarlier p m) := by
    intro m hm
    induction m with
    | zero => exact Nat.coprime_one_right k
    | succ m ih =>
      unfold prodEarlier
      exact (ih (by omega)).mul_right (hcop (m + 1) (by omega) hm)
  unfold zsig
  let W := p ^ d - 1
  let E := prodEarlier p (d - 1)
  have hcop_E : Nat.Coprime k E := by
    cases d with
    | zero => exact Nat.coprime_one_right k
    | succ d' => exact hcop_prod d' (Nat.lt_succ_self d')
  have hcop_Epow : Nat.Coprime k (E ^ (W + 1)) := hcop_E.pow_right (W + 1)
  have hcop_g : Nat.Coprime k (Nat.gcd W (E ^ (W + 1))) :=
    hcop_Epow.coprime_dvd_right (Nat.gcd_dvd_right W (E ^ (W + 1)))
  have hmul : W / Nat.gcd W (E ^ (W + 1)) * Nat.gcd W (E ^ (W + 1)) = W :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left W (E ^ (W + 1)))
  change k ∣ W / Nat.gcd W (E ^ (W + 1))
  change k ∣ W at hk
  rw [← hmul] at hk
  exact hcop_g.dvd_of_dvd_mul_right hk

private theorem polyNorm_coeff (p : Nat) (f : PolyMod p) (i : Nat) :
    (polyNorm p f).getD i 0 = f.getD i 0 % p := by
  induction f generalizing i with
  | nil => simp [polyNorm]
  | cons a as ih =>
    simp only [polyNorm]
    cases htail : polyNorm p as with
    | nil =>
      cases hmod : a % p with
      | zero =>
        cases i with
        | zero => simp [hmod]
        | succ j =>
          have hj := ih j
          rw [htail] at hj
          simpa using hj
      | succ k =>
        cases i with
        | zero => simp [hmod]
        | succ j =>
          have hj := ih j
          rw [htail] at hj
          simpa using hj
    | cons b bs =>
      cases i with
      | zero => simp
      | succ j =>
        have hj := ih j
        rw [htail] at hj
        simpa using hj

private theorem polyNorm_eq_of_coeff_eq (p : Nat) (f g : PolyMod p)
    (h : ∀ i, f.getD i 0 % p = g.getD i 0 % p) :
    polyNorm p f = polyNorm p g := by
  induction f generalizing g with
  | nil =>
    induction g with
    | nil => rfl
    | cons b bs ihg =>
      have h0 : 0 = b % p := by simpa using h 0
      have htail : polyNorm p bs = [] := (ihg (fun j => by simpa using h (j + 1))).symm
      simp [polyNorm, htail, ← h0]
  | cons a as ihf =>
    cases g with
    | nil =>
      have h0 : a % p = 0 := by simpa using h 0
      have htail : polyNorm p as = [] := ihf [] (fun j => by simpa using h (j + 1))
      simp [polyNorm, htail, h0]
    | cons b bs =>
      have h0 : a % p = b % p := by simpa using h 0
      have htail : polyNorm p as = polyNorm p bs := ihf bs (fun j => by simpa using h (j + 1))
      simp [polyNorm, htail, h0]

private theorem polyEqMod_iff_coeff (p : Nat) (f g : PolyMod p) :
    polyEqMod p f g ↔ ∀ i, f.getD i 0 % p = g.getD i 0 % p := by
  constructor
  · intro h i
    rw [← polyNorm_coeff, ← polyNorm_coeff, h]
  · exact polyNorm_eq_of_coeff_eq p f g

private theorem polyAddRaw_coeff (f g : List Nat) (i : Nat) :
    (polyAddRaw f g).getD i 0 = f.getD i 0 + g.getD i 0 := by
  induction f generalizing g i with
  | nil => simp [polyAddRaw]
  | cons a fs ih =>
    cases g with
    | nil => simp [polyAddRaw]
    | cons b gs =>
      cases i with
      | zero => simp [polyAddRaw]
      | succ j => simpa [polyAddRaw] using ih gs j

private theorem polyAdd_coeff (p : Nat) (f g : PolyMod p) (i : Nat) :
    (polyAdd p f g).getD i 0 = (f.getD i 0 + g.getD i 0) % p := by
  rw [polyAdd, polyNorm_coeff, polyAddRaw_coeff]

private theorem list_map_getD (f : Nat → Nat) (hf0 : f 0 = 0) (l : List Nat) (i : Nat) :
    (l.map f).getD i 0 = f (l.getD i 0) := by
  induction l generalizing i with
  | nil => simp [hf0]
  | cons a as ih =>
    cases i with
    | zero => simp
    | succ j => simpa using ih j

private theorem polySub_add_cancel (p : Nat) (hp : 0 < p) (f g : PolyMod p) :
    polyEqMod p (polyAdd p (polySub p f g) g) f := by
  rw [polyEqMod_iff_coeff]
  intro i
  rw [polyAdd_coeff, polySub, polyAdd_coeff, polyNeg, polyNorm_coeff]
  have hf0 : (fun a => (p - a % p) % p) 0 = 0 := by simp
  rw [list_map_getD _ hf0]
  let a := f.getD i 0
  let b := g.getD i 0
  have hb_lt : b % p < p := Nat.mod_lt b hp
  have hb_le : b % p ≤ b := Nat.mod_le b p
  have h1 : (p - b % p + b) % p = 0 := by
    have : p - b % p + b = p + (b - b % p) := by omega
    rw [this, Nat.add_mod, Nat.mod_self, Nat.zero_add]
    have hdiv : b - b % p = p * (b / p) := by
      have := Nat.div_add_mod b p
      omega
    rw [hdiv, Nat.mul_mod_right, Nat.zero_mod]
  change (((a + (p - b % p) % p % p) % p + b) % p) % p = a % p
  calc
    (((a + (p - b % p) % p % p) % p + b) % p) % p
      = ((a + (p - b % p) % p) + b) % p := by simp [Nat.add_mod]
    _ = (a + ((p - b % p) % p + b)) % p := by rw [Nat.add_assoc]
    _ = (a + (p - b % p + b) % p) % p := by simp [Nat.add_mod]
    _ = (a + 0) % p := by rw [h1]
    _ = a % p := by simp

private def cauchySum (f g : List Nat) (n : Nat) : Nat → Nat
  | 0 => f.getD 0 0 * g.getD n 0
  | k + 1 => cauchySum f g n k + f.getD (k + 1) 0 * g.getD (n - (k + 1)) 0

private theorem cauchySum_nil (g : List Nat) (n k : Nat) :
    cauchySum [] g n k = 0 := by
  induction k with
  | zero => simp [cauchySum]
  | succ k ih => simp [cauchySum, ih]

private theorem cauchySum_cons_succ (a : Nat) (fs g : List Nat) (j k : Nat) :
    cauchySum (a :: fs) g (j + 1) (k + 1) =
      a * g.getD (j + 1) 0 + cauchySum fs g j k := by
  induction k with
  | zero => simp [cauchySum]
  | succ k ih =>
    rw [cauchySum, ih, cauchySum, Nat.add_assoc]
    simp only [Nat.succ_sub_succ, List.getD_cons_succ]

private theorem polyMulRaw_coeff (f g : List Nat) (i : Nat) :
    (polyMulRaw f g).getD i 0 = cauchySum f g i i := by
  induction f generalizing i with
  | nil => simp [polyMulRaw, cauchySum_nil]
  | cons a fs ih =>
    cases i with
    | zero =>
      simp only [polyMulRaw, polyAddRaw_coeff, cauchySum, List.getD_cons_zero]
      have hf0 : (fun b => a * b) 0 = 0 := Nat.mul_zero a
      rw [list_map_getD _ hf0]
      simp
    | succ j =>
      rw [polyMulRaw, polyAddRaw_coeff, cauchySum_cons_succ]
      have hf0 : (fun b => a * b) 0 = 0 := Nat.mul_zero a
      rw [list_map_getD _ hf0, List.getD_cons_succ, ih j]

private theorem polyMul_coeff (p : Nat) (f g : PolyMod p) (i : Nat) :
    (polyMul p f g).getD i 0 = cauchySum f g i i % p := by
  rw [polyMul, polyNorm_coeff, polyMulRaw_coeff]

/-! ### Main Disproof -/

private theorem zsig_two_two : zsig 2 2 = 3 := by
  unfold zsig prodEarlier
  change 3 / Nat.gcd 3 1 = 3
  rw [Nat.gcd_one_right]

private theorem hasCommonDivisorGt_two_three_one : HasCommonDivisorGt 2 3 1 := by
  refine ⟨[1, 1, 1], ?_, ?_, ⟨[1, 1], rfl⟩, ⟨[0, 1], rfl⟩⟩
  · intro h
    cases h
  · exact Nat.lt_succ_self 1

/-- Disproof of Jianing Song's 2023 conjecture on OEIS A261524. -/
public theorem song_a261524_disproof :
    ¬ (∀ d : Nat, 0 < d →
        (HasCommonDivisorGt 2 (zsig d 2) 1 ↔ d % 2 = 1 ∧ d ≠ 1 ∧ d ≠ 15 ∧ d ≠ 21)) := by
  intro hConj
  have h2 := hConj 2 (Nat.zero_lt_succ 1)
  rw [zsig_two_two] at h2
  have hOdd : 2 % 2 = 1 := (h2.mp hasCommonDivisorGt_two_three_one).1
  exact Nat.zero_ne_one hOdd

end SongA261524
