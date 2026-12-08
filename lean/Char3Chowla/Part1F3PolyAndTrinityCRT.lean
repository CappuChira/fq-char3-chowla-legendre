import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Norm.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Repo D Char-3 Kernel: `F_3[T]` Frobenius-3 Splitting, Algebraic Jacobi Symbol & Trinity CRT
Standalone Lean 4.36 formalization of the `q = 3` polynomial algebraic kernel:
(1) Frobenius-3 splitting & derivative law; (2) Miraculous Squarefreeness of `F'`, `A0`, `B0`;
(3) Constructive Euclidean Jacobi symbol `jacobiF3`, resultant bridge, QR, and Euler's Criterion;
(4) Stickelberger parity, Unfactored Legendrification, and Zero-Sign Reciprocity Form A;
(5) Frobenius-Cyclic Trinity syzygies and all 11 CRT Degree-1 Linearizations.
-/
open scoped BigOperators Polynomial Classical
open Polynomial UniqueFactorizationMonoid
namespace Char3Chowla
noncomputable section
/-- Shorthand for the polynomial ring `F_3[T]`. -/
abbrev F3Poly := Polynomial (ZMod 3)

/-! ## Section 1: `F_3[T]` Frobenius-3 Cube Splitting & Derivative Law -/
section F3Splitting
lemma zmod3_cases (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
lemma zmod3_cube (a : ZMod 3) : a ^ 3 = a := by rcases zmod3_cases a with rfl | rfl | rfl <;> decide
lemma poly_C_three : C (3 : ZMod 3) = (0 : F3Poly) := by rw [show (3 : ZMod 3) = 0 by decide, map_zero]
lemma poly_C_two : C (2 : ZMod 3) = (-1 : F3Poly) := by rw [show (2 : ZMod 3) = -1 by decide, map_neg, map_one]
lemma poly_three_eq_zero : (3 : F3Poly) = 0 := by rw [← Polynomial.C_ofNat, poly_C_three]
lemma poly_two_eq_neg_one : (2 : F3Poly) = -1 := by rw [← Polynomial.C_ofNat, poly_C_two]
lemma poly_add_cube (f g : F3Poly) : (f + g) ^ 3 = f ^ 3 + g ^ 3 := by
  rw [show (f + g) ^ 3 = f ^ 3 + g ^ 3 + 3 * (f ^ 2 * g + f * g ^ 2) by ring, poly_three_eq_zero, zero_mul, add_zero]
lemma poly_sub_cube (f g : F3Poly) : (f - g) ^ 3 = f ^ 3 - g ^ 3 := by
  rw [show (f - g) ^ 3 = f ^ 3 - g ^ 3 + 3 * (f * g ^ 2 - f ^ 2 * g) by ring, poly_three_eq_zero, zero_mul, add_zero]
lemma poly_sum_cube {ι : Type*} (s : Finset ι) (f : ι → F3Poly) : (∑ i ∈ s, f i) ^ 3 = ∑ i ∈ s, (f i) ^ 3 := by
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => rw [Finset.sum_insert ha, poly_add_cube, ih, Finset.sum_insert ha]
lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → F3Poly) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by rw [← Polynomial.lcoeff_apply, map_sum]; rfl
lemma coeff_cube (f : F3Poly) (k : ℕ) : (f ^ 3).coeff k = if 3 ∣ k then f.coeff (k / 3) else 0 := by
  conv_lhs => rw [f.as_sum_range, poly_sum_cube]
  simp_rw [show ∀ i : ℕ, (monomial i (f.coeff i)) ^ 3 = monomial (3 * i) (f.coeff i) from
    fun i => by rw [monomial_pow, zmod3_cube, mul_comm]]
  rw [coeff_finset_sum]; simp_rw [coeff_monomial]; split_ifs with h3
  · rcases h3 with ⟨m, rfl⟩; rw [Nat.mul_div_cancel_left m (by norm_num : 0 < 3)]
    by_cases hm : m < f.natDegree + 1
    · rw [Finset.sum_eq_single m (fun b _ hbm => by simp [show 3 * b ≠ 3 * m by omega])
        (fun h => absurd (Finset.mem_range.mpr hm) h)]; simp
    · rw [Finset.sum_eq_zero fun b hb => by have := Finset.mem_range.mp hb; simp [show 3 * b ≠ 3 * m by omega],
        coeff_eq_zero_of_natDegree_lt (by omega)]
  · exact Finset.sum_eq_zero fun b _ => by simp [show 3 * b ≠ k from fun h => h3 ⟨b, h.symm⟩]
/-- Extract the `r`-th Frobenius-3 slice (`r ∈ {0, 1, 2}`) of a polynomial over `F_3`. -/
def f3Part (r : ℕ) (f : F3Poly) : F3Poly :=
  ∑ k ∈ Finset.range (f.natDegree / 3 + 1), monomial k (f.coeff (3 * k + r))
lemma coeff_f3Part (r : ℕ) (f : F3Poly) (k : ℕ) : (f3Part r f).coeff k = f.coeff (3 * k + r) := by
  unfold f3Part; rw [coeff_finset_sum]; simp_rw [coeff_monomial]
  by_cases hk : k < f.natDegree / 3 + 1
  · rw [Finset.sum_eq_single k (fun _ _ hbk => by simp [hbk]) (fun h => absurd (Finset.mem_range.mpr hk) h)]; simp
  · rw [Finset.sum_eq_zero fun b hb => by have := Finset.mem_range.mp hb; simp [show b ≠ k by omega]]
    exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
/-- Frobenius-3 cube splitting extracting `(F0, F1, F2)` with `f = F0^3 + X * F1^3 + X^2 * F2^3`. -/
def f3Split (f : F3Poly) : F3Poly × F3Poly × F3Poly := (f3Part 0 f, f3Part 1 f, f3Part 2 f)
/-- Recombine `(F0, F1, F2)` into `F0^3 + X * F1^3 + X^2 * F2^3`. -/
def f3Combine (F0 F1 F2 : F3Poly) : F3Poly := F0 ^ 3 + X * F1 ^ 3 + X ^ 2 * F2 ^ 3
lemma coeff_X_pow_mul_cube (f : F3Poly) (r n : ℕ) :
    (X ^ r * f ^ 3).coeff n = if r ≤ n ∧ 3 ∣ (n - r) then f.coeff ((n - r) / 3) else 0 := by
  rw [coeff_X_pow_mul']; split_ifs with h1 h2 h2
  · rw [coeff_cube]; simp [h2.2]
  · rw [coeff_cube]; simp [show ¬(3 ∣ (n - r)) from fun h => h2 ⟨h1, h⟩]
  · exact absurd h2.1 h1
  · rfl
lemma coeff_f3Combine (F0 F1 F2 : F3Poly) (n : ℕ) :
    (f3Combine F0 F1 F2).coeff n =
      if n % 3 = 0 then F0.coeff (n / 3) else if n % 3 = 1 then F1.coeff (n / 3) else F2.coeff (n / 3) := by
  unfold f3Combine
  rw [coeff_add, coeff_add, coeff_cube, show X * F1 ^ 3 = X ^ 1 * F1 ^ 3 by simp, coeff_X_pow_mul_cube, coeff_X_pow_mul_cube]
  rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h | h | h
  · simp [h, Nat.dvd_of_mod_eq_zero h, show ¬(1 ≤ n ∧ 3 ∣ (n - 1)) by omega, show ¬(2 ≤ n ∧ 3 ∣ (n - 2)) by omega]
  · simp [h, show ¬(3 ∣ n) by omega, show 1 ≤ n ∧ 3 ∣ (n - 1) by omega,
      show ¬(2 ≤ n ∧ 3 ∣ (n - 2)) by omega, show (n - 1) / 3 = n / 3 by omega]
  · simp [h, show ¬(3 ∣ n) by omega, show ¬(1 ≤ n ∧ 3 ∣ (n - 1)) by omega,
      show 2 ≤ n ∧ 3 ∣ (n - 2) by omega, show (n - 2) / 3 = n / 3 by omega]
theorem f3Combine_f3Split (f : F3Poly) : let (F0, F1, F2) := f3Split f; f3Combine F0 F1 F2 = f := by
  ext n; simp only [coeff_f3Combine, coeff_f3Part]; split_ifs with h0 h1 <;> (congr 1; omega)
theorem f3Split_f3Combine (F0 F1 F2 : F3Poly) : f3Split (f3Combine F0 F1 F2) = (F0, F1, F2) := by
  simp only [f3Split, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ext k <;> rw [coeff_f3Part, coeff_f3Combine]
  · simp only [show (3 * k + 0) % 3 = 0 by omega, ↓reduceIte, show (3 * k + 0) / 3 = k by omega]
  · rw [show (3 * k + 1) % 3 = 1 by omega, show (3 * k + 1) / 3 = k by omega]; simp
  · simp only [show (3 * k + 2) % 3 ≠ 0 by omega, show (3 * k + 2) % 3 ≠ 1 by omega, ↓reduceIte, show (3 * k + 2) / 3 = k by omega]
lemma deriv_cube (f : F3Poly) : derivative (f ^ 3) = 0 := by
  rw [derivative_pow, show C ((3 : ℕ) : ZMod 3) = (0 : F3Poly) by simpa using poly_C_three, zero_mul, zero_mul]
/-- Derivative law in `F_3[T]`: `∂_T (F0^3 + T F1^3 + T^2 F2^3) = F1^3 - T F2^3`. -/
theorem deriv_f3Combine (F0 F1 F2 : F3Poly) : derivative (f3Combine F0 F1 F2) = F1 ^ 3 - X * F2 ^ 3 := by
  unfold f3Combine
  rw [derivative_add, derivative_add, deriv_cube, zero_add, derivative_mul, derivative_X, one_mul, deriv_cube,
    mul_zero, add_zero, derivative_mul, derivative_pow, derivative_X, mul_one, deriv_cube, mul_zero, add_zero]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; rw [poly_C_two]; ring

end F3Splitting

/-! ## Section 2: Miraculous Squarefreeness of `F'`, `A_0`, and `B_0` -/
section MiraculousSquarefree
/-- Characteristic-3 derivative polynomial `F'(F1, F2) = F1^3 - T F2^3`. -/
def Fprime (F1 F2 : F3Poly) : F3Poly := F1 ^ 3 - X * F2 ^ 3
/-- Companion polynomial `A_0(F0, F2) = F0^3 - T^2 F2^3`. -/
def A0 (F0 F2 : F3Poly) : F3Poly := F0 ^ 3 - X ^ 2 * F2 ^ 3
/-- Companion polynomial `B_0(F0, F1) = F0^3 - T F1^3`. -/
def B0 (F0 F1 : F3Poly) : F3Poly := F0 ^ 3 - X * F1 ^ 3
lemma deriv_Fprime (F1 F2 : F3Poly) : derivative (Fprime F1 F2) = -(F2 ^ 3) := by
  unfold Fprime; rw [derivative_sub, deriv_cube, derivative_mul, derivative_X, one_mul, deriv_cube, mul_zero, add_zero, zero_sub]
lemma deriv_A0 (F0 F2 : F3Poly) : derivative (A0 F0 F2) = X * F2 ^ 3 := by
  unfold A0; rw [derivative_sub, deriv_cube, zero_sub, derivative_mul, derivative_pow, derivative_X, mul_one, deriv_cube, mul_zero, add_zero]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; rw [poly_C_two]; ring
lemma deriv_B0 (F0 F1 : F3Poly) : derivative (B0 F0 F1) = -(F1 ^ 3) := by simpa [B0, Fprime] using deriv_Fprime F0 F1
lemma eq_cube_of_deriv_eq_zero {f : F3Poly} (h : derivative f = 0) : ∃ g : F3Poly, f = g ^ 3 := by
  have hs := f3Combine_f3Split f; dsimp only [f3Split] at hs
  have hderiv : f3Part 1 f ^ 3 - X * f3Part 2 f ^ 3 = 0 := by rw [← deriv_f3Combine (f3Part 0 f), hs, h]
  have hcoeff : ∀ k : ℕ, (f3Part 1 f).coeff k = 0 ∧ (f3Part 2 f).coeff k = 0 := fun k => by
    have h0 : (f3Part 1 f ^ 3 - X * f3Part 2 f ^ 3).coeff (3 * k) = 0 := by rw [hderiv, coeff_zero]
    have h1 : (f3Part 1 f ^ 3 - X * f3Part 2 f ^ 3).coeff (3 * k + 1) = 0 := by rw [hderiv, coeff_zero]
    rw [coeff_sub, coeff_cube, show X * f3Part 2 f ^ 3 = X ^ 1 * f3Part 2 f ^ 3 by simp, coeff_X_pow_mul_cube] at h0 h1
    simp only [show 3 ∣ 3 * k from ⟨k, rfl⟩, show ¬(1 ≤ 3 * k ∧ 3 ∣ (3 * k - 1)) by omega,
      ↓reduceIte, show 3 * k / 3 = k by omega, sub_zero] at h0
    simp only [show ¬(3 ∣ (3 * k + 1)) by omega, show 1 ≤ 3 * k + 1 ∧ 3 ∣ (3 * k + 1 - 1) by omega,
      ↓reduceIte, show (3 * k + 1 - 1) / 3 = k by omega, zero_sub, neg_eq_zero] at h1
    exact ⟨h0, h1⟩
  refine ⟨f3Part 0 f, ?_⟩
  conv_lhs => rw [← hs]
  rw [f3Combine, show f3Part 1 f = 0 by ext k; exact (hcoeff k).1, show f3Part 2 f = 0 by ext k; exact (hcoeff k).2]; ring
lemma isCoprime_of_no_common_irreducible {a b : F3Poly}
    (h : ∀ p : F3Poly, Irreducible p → p ∣ a → ¬(p ∣ b)) : IsCoprime a b := by
  by_contra hnc
  have hnu : ¬ IsUnit (EuclideanDomain.gcd a b) := fun hu => by
    obtain ⟨u, hu_eq⟩ := hu.exists_left_inv
    exact hnc ⟨u * EuclideanDomain.gcdA a b, u * EuclideanDomain.gcdB a b, by
      rw [show (u * EuclideanDomain.gcdA a b) * a + (u * EuclideanDomain.gcdB a b) * b =
        u * (a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b) by ring, ← EuclideanDomain.gcd_eq_gcd_ab, hu_eq]⟩
  have hne : EuclideanDomain.gcd a b ≠ 0 := fun h0 =>
    h X irreducible_X ((EuclideanDomain.gcd_eq_zero_iff.mp h0).1 ▸ dvd_zero X)
      ((EuclideanDomain.gcd_eq_zero_iff.mp h0).2 ▸ dvd_zero X)
  obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hne
  exact h p hp_irr (dvd_trans hp_dvd (EuclideanDomain.gcd_dvd_left a b)) (dvd_trans hp_dvd (EuclideanDomain.gcd_dvd_right a b))
/-- Over `F_3[T]`, a polynomial is squarefree iff it is coprime to its derivative. -/
theorem squarefree_iff_isCoprime_deriv (f : F3Poly) : Squarefree f ↔ IsCoprime f (derivative f) := by
  constructor
  · intro hsf; apply isCoprime_of_no_common_irreducible; intro p hp hpf hpdf
    rcases hpf with ⟨q, rfl⟩; rw [derivative_mul] at hpdf
    have hpd : p ∣ derivative p * q := by simpa [add_sub_cancel_right] using dvd_sub hpdf (dvd_mul_right p (derivative q))
    rcases hp.prime.dvd_or_dvd hpd with hpp | ⟨r, rfl⟩
    · have hd0 : derivative p = 0 := by
        by_contra hne
        have hp_deg : p.natDegree ≠ 0 := fun h0 => by
          obtain ⟨c, hc⟩ := natDegree_eq_zero.mp h0; rw [← hc, derivative_C] at hne; exact hne rfl
        have := natDegree_derivative_lt hp_deg; have := natDegree_le_of_dvd hpp hne; omega
      obtain ⟨g, rfl⟩ := eq_cube_of_deriv_eq_zero hd0
      have hng : ¬ IsUnit g := fun hu => hp.not_isUnit (hu.pow 3)
      exact (hp.isUnit_or_isUnit (show g ^ 3 = g * g ^ 2 by ring)).elim hng
        (fun hu2 => hng (isUnit_of_dvd_unit (dvd_pow_self g (by norm_num : 2 ≠ 0)) hu2))
    · exact hp.not_isUnit (hsf p ⟨r, by ring⟩)
  · intro hcop x ⟨q, hq⟩; subst hq
    exact hcop.isUnit_of_dvd' ⟨x * q, by ring⟩ (by
      rw [derivative_mul, derivative_mul]
      exact dvd_add (dvd_mul_of_dvd_left (dvd_add (dvd_mul_left x _) (dvd_mul_right x _)) _)
        (dvd_mul_of_dvd_left (dvd_mul_right x x) _))
/-- Miraculous Squarefreeness of `F'`: `F1^3 - T F2^3` is squarefree iff `IsCoprime F1 F2`. -/
theorem miraculous_squarefree_Fprime (F1 F2 : F3Poly) : Squarefree (Fprime F1 F2) ↔ IsCoprime F1 F2 := by
  rw [squarefree_iff_isCoprime_deriv, deriv_Fprime]; constructor
  · intro hcop; apply isCoprime_of_no_common_irreducible; intro p hp hp1 hp2
    exact hp.not_isUnit (hcop.isUnit_of_dvd'
      (dvd_sub (dvd_pow hp1 (by norm_num : 3 ≠ 0)) (dvd_mul_of_dvd_right (dvd_pow hp2 (by norm_num : 3 ≠ 0)) X))
      (dvd_neg.mpr (dvd_pow hp2 (by norm_num : 3 ≠ 0))))
  · intro hcop; apply isCoprime_of_no_common_irreducible; intro p hp hpa hpb
    have hp2 := hp.prime.dvd_of_dvd_pow (dvd_neg.mp hpb)
    exact hp.not_isUnit (hcop.isUnit_of_dvd'
      (hp.prime.dvd_of_dvd_pow (by simpa [Fprime] using dvd_add hpa (dvd_mul_of_dvd_right (dvd_pow hp2 (by norm_num : 3 ≠ 0)) X))) hp2)
theorem isCoprime_deriv_Fprime {F1 F2 : F3Poly} (h : IsCoprime F1 F2) : Squarefree (Fprime F1 F2) := (miraculous_squarefree_Fprime F1 F2).mpr h
/-- Miraculous Squarefreeness of `A_0`: `F0^3 - T^2 F2^3` is squarefree iff `IsCoprime F0 (T F2)`. -/
theorem miraculous_squarefree_A0 (F0 F2 : F3Poly) : Squarefree (A0 F0 F2) ↔ IsCoprime F0 (X * F2) := by
  rw [squarefree_iff_isCoprime_deriv, deriv_A0]; constructor
  · intro hcop; apply isCoprime_of_no_common_irreducible; intro p hp hp0 hpx2
    rcases hp.prime.dvd_or_dvd hpx2 with hpx | hp2
    · exact hp.not_isUnit (hcop.isUnit_of_dvd'
        (dvd_sub (dvd_pow hp0 (by norm_num : 3 ≠ 0)) (dvd_mul_of_dvd_left (dvd_pow hpx (by norm_num : 2 ≠ 0)) _))
        (dvd_mul_of_dvd_left hpx _))
    · exact hp.not_isUnit (hcop.isUnit_of_dvd'
        (dvd_sub (dvd_pow hp0 (by norm_num : 3 ≠ 0)) (dvd_mul_of_dvd_right (dvd_pow hp2 (by norm_num : 3 ≠ 0)) _))
        (dvd_mul_of_dvd_right (dvd_pow hp2 (by norm_num : 3 ≠ 0)) _))
  · intro hcop; apply isCoprime_of_no_common_irreducible; intro p hp hpa hpb
    have hpx2 : p ∣ X * F2 := (hp.prime.dvd_or_dvd hpb).elim (fun hpx => dvd_mul_of_dvd_left hpx F2)
      (fun hp2c => dvd_mul_of_dvd_right (hp.prime.dvd_of_dvd_pow hp2c) X)
    have hpt : p ∣ X ^ 2 * F2 ^ 3 := by rw [show X ^ 2 * F2 ^ 3 = X * (X * F2 ^ 3) by ring]; exact dvd_mul_of_dvd_right hpb X
    exact hp.not_isUnit (hcop.isUnit_of_dvd' (hp.prime.dvd_of_dvd_pow (by simpa [A0] using dvd_add hpa hpt)) hpx2)
theorem isCoprime_deriv_A0 {F0 F2 : F3Poly} (h : IsCoprime F0 (X * F2)) : Squarefree (A0 F0 F2) := (miraculous_squarefree_A0 F0 F2).mpr h
/-- Miraculous Squarefreeness of `B_0`: `F0^3 - T F1^3` is squarefree iff `IsCoprime F0 F1`. -/
theorem miraculous_squarefree_B0 (F0 F1 : F3Poly) : Squarefree (B0 F0 F1) ↔ IsCoprime F0 F1 := by simpa [B0, Fprime] using miraculous_squarefree_Fprime F0 F1
theorem isCoprime_deriv_B0 {F0 F1 : F3Poly} (h : IsCoprime F0 F1) : Squarefree (B0 F0 F1) := (miraculous_squarefree_B0 F0 F1).mpr h

end MiraculousSquarefree

/-! ## Section 3: Algebraic Char-3 Jacobi Symbol `jacobiF3`, Reciprocity & Euler Agreement -/
section JacobiAndReciprocity
/-- Canonical multiplicative embedding `F_3 → ℤ` sending `0 ↦ 0`, `1 ↦ 1`, `2 ↦ -1`. -/
def zmod3ToInt (a : ZMod 3) : ℤ := if a = 0 then 0 else if a = 1 then 1 else -1
lemma zmod3ToInt_mul (a b : ZMod 3) : zmod3ToInt (a * b) = zmod3ToInt a * zmod3ToInt b := by
  rcases zmod3_cases a with rfl | rfl | rfl <;> rcases zmod3_cases b with rfl | rfl | rfl <;> rfl
lemma zmod3ToInt_pow (a : ZMod 3) (n : ℕ) : zmod3ToInt (a ^ n) = (zmod3ToInt a) ^ n := by
  induction n with | zero => simp [zmod3ToInt] | succ k ih => rw [pow_succ, pow_succ, zmod3ToInt_mul, ih]
lemma zmod3ToInt_eq_zero_iff (a : ZMod 3) : zmod3ToInt a = 0 ↔ a = 0 := by
  rcases zmod3_cases a with rfl | rfl | rfl <;> decide
lemma zmod3ToInt_sq_of_ne_zero {a : ZMod 3} (ha : a ≠ 0) : (zmod3ToInt a) ^ 2 = 1 := by
  rcases zmod3_cases a with rfl | rfl | rfl <;> simp_all [zmod3ToInt]
lemma zmod3ToInt_cube (a : ZMod 3) : (zmod3ToInt a) ^ 3 = zmod3ToInt a := by
  rcases zmod3_cases a with rfl | rfl | rfl <;> rfl
/-- Monic normalization of a polynomial in `F_3[T]`. -/
def monicNorm (p : F3Poly) : F3Poly := C p.leadingCoeff⁻¹ * p
lemma monicNorm_monic {p : F3Poly} (hp : p ≠ 0) : (monicNorm p).Monic := by
  unfold monicNorm; rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hp)]
lemma natDegree_monicNorm (p : F3Poly) : (monicNorm p).natDegree = p.natDegree := by
  by_cases hp : p = 0
  · subst hp; simp [monicNorm]
  · exact natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hp))
lemma monicNorm_of_monic {p : F3Poly} (hp : p.Monic) : monicNorm p = p := by
  unfold monicNorm; rw [hp.leadingCoeff, inv_one, map_one, one_mul]
lemma monicNorm_C_mul {c : ZMod 3} {p : F3Poly} (hc : c ≠ 0) : monicNorm (C c * p) = monicNorm p := by
  by_cases hp : p = 0
  · subst hp; simp [monicNorm]
  · unfold monicNorm; rw [leadingCoeff_mul, leadingCoeff_C, mul_inv, map_mul]
    rw [show C c⁻¹ * C p.leadingCoeff⁻¹ * (C c * p) = C p.leadingCoeff⁻¹ * (C (c⁻¹ * c) * p) by rw [map_mul]; ring,
      inv_mul_cancel₀ hc, map_one, one_mul]
lemma C_lc_mul_monicNorm {p : F3Poly} (hp : p ≠ 0) : C p.leadingCoeff * monicNorm p = p := by
  unfold monicNorm; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hp), map_one, one_mul]
lemma poly_mod_eq_of_dvd_sub {A B R : F3Poly} (hR : R.degree < B.degree) (hdvd : B ∣ A - R) : A % B = R := by
  have hB : B ≠ 0 := fun h0 => by rw [h0, degree_zero] at hR; exact not_lt_bot hR
  have hsub : B ∣ A % B - R := by
    simpa [sub_sub_sub_cancel_left] using dvd_sub hdvd ⟨A / B, (eq_sub_of_add_eq (EuclideanDomain.div_add_mod A B)).symm⟩
  by_contra hne
  exact not_lt_of_ge (Polynomial.degree_le_of_dvd hsub (sub_ne_zero.mpr hne))
    (lt_of_le_of_lt (degree_sub_le _ _) (max_lt (Polynomial.degree_mod_lt A hB) hR))
lemma poly_mod_eq_self_of_lt {A B : F3Poly} (hlt : A.degree < B.degree) : A % B = A := poly_mod_eq_of_dvd_sub hlt (by simp)
lemma poly_mod_C_mul {A B : F3Poly} {c : ZMod 3} (hc : c ≠ 0) : A % (C c * B) = A % B := by
  by_cases hB : B = 0
  · subst hB; simp
  · refine poly_mod_eq_of_dvd_sub (by rw [degree_C_mul hc]; exact Polynomial.degree_mod_lt A hB) ⟨C c⁻¹ * (A / B), ?_⟩
    rw [show C c * B * (C c⁻¹ * (A / B)) = B * (A / B) by
      rw [mul_assoc, mul_left_comm B, ← mul_assoc (C c), ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]]
    exact (eq_sub_of_add_eq (EuclideanDomain.div_add_mod A B)).symm
lemma poly_mod_add (A1 A2 B : F3Poly) : (A1 + A2) % B = A1 % B + A2 % B := by
  by_cases hB : B = 0
  · subst hB; simp
  · refine poly_mod_eq_of_dvd_sub (lt_of_le_of_lt (degree_add_le _ _)
      (max_lt (Polynomial.degree_mod_lt A1 hB) (Polynomial.degree_mod_lt A2 hB))) ⟨A1 / B + A2 / B, ?_⟩
    linear_combination -(EuclideanDomain.div_add_mod A1 B + EuclideanDomain.div_add_mod A2 B)
lemma poly_mod_C_mul_left (c : ZMod 3) (A B : F3Poly) : (C c * A) % B = C c * (A % B) := by
  by_cases hB : B = 0
  · subst hB; simp
  · by_cases hc : c = 0
    · subst hc; simp
    · refine poly_mod_eq_of_dvd_sub (by rw [degree_C_mul hc]; exact Polynomial.degree_mod_lt A hB) ⟨C c * (A / B), ?_⟩
      linear_combination -(C c * EuclideanDomain.div_add_mod A B)
lemma poly_mod_mul_left (A1 A2 B : F3Poly) : ((A1 % B) * A2) % B = (A1 * A2) % B := by
  by_cases hB : B = 0
  · subst hB; simp
  · symm; refine poly_mod_eq_of_dvd_sub (Polynomial.degree_mod_lt _ hB) ⟨(A1 / B) * A2 + ((A1 % B) * A2) / B, ?_⟩
    linear_combination -(A2 * EuclideanDomain.div_add_mod A1 B + EuclideanDomain.div_add_mod ((A1 % B) * A2) B)
lemma poly_mod_finset_sum {ι : Type*} (s : Finset ι) (f : ι → F3Poly) (B : F3Poly) :
    (∑ i ∈ s, f i) % B = ∑ i ∈ s, (f i) % B := by
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => rw [Finset.sum_insert ha, poly_mod_add, ih, Finset.sum_insert ha]
lemma poly_eq_sum_lt {P : F3Poly} {n : ℕ} (hP : P.degree < (n : WithBot ℕ)) :
    P = ∑ k : Fin n, C (P.coeff k.1) * X ^ k.1 := by
  ext m; rw [coeff_finset_sum]; simp_rw [coeff_C_mul, coeff_X_pow]
  by_cases hm : m < n
  · rw [Finset.sum_eq_single (⟨m, hm⟩ : Fin n) (fun b _ hb => by simp [show m ≠ b.1 from fun h => hb (Fin.ext h.symm)])
      (fun h => absurd (Finset.mem_univ _) h)]; simp
  · rw [Finset.sum_eq_zero fun b _ => by simp [show m ≠ b.1 by omega]]
    exact coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hP (WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hm)))
lemma degree_mod_lt_natDegree {A B : F3Poly} (hB : B ≠ 0) : (A % B).degree < (B.natDegree : WithBot ℕ) := by
  have h := Polynomial.degree_mod_lt A hB; rwa [degree_eq_natDegree hB] at h
/-- Multiplication-by-`A` matrix on `F_3[T]/(B)` in the monomial basis `{1, T, ..., T^{deg B - 1}}`. -/
def mulMat (A B : F3Poly) : Matrix (Fin B.natDegree) (Fin B.natDegree) (ZMod 3) :=
  fun i j => ((A * X ^ j.1) % B).coeff i.1
/-- Determinant of `mulMat A B` (hides the dependent `Fin B.natDegree` index type). -/
def mulDet (A B : F3Poly) : ZMod 3 := (mulMat A B).det
/-- Resultant determinant `det(M_A on F_3[T]/(B))` in `F_3` (`0` if `B = 0`). -/
def resF3 (A B : F3Poly) : ZMod 3 := if B = 0 then 0 else mulDet A (monicNorm B)
lemma resF3_of_monic {A B : F3Poly} (hB : B.Monic) : resF3 A B = mulDet A B := by
  unfold resF3; simp only [hB.ne_zero, ↓reduceIte, monicNorm_of_monic hB]
lemma mulMat_mod (A B : F3Poly) : mulMat (A % B) B = mulMat A B := by ext i j; simp only [mulMat, poly_mod_mul_left]
lemma mulMat_one {B : F3Poly} (hB : B ≠ 0) : mulMat 1 B = 1 := by
  ext i j; simp only [mulMat, one_mul, Matrix.one_apply]
  have hlt : (X ^ j.1 : F3Poly).degree < B.degree := by rw [degree_X_pow, degree_eq_natDegree hB]; exact WithBot.coe_lt_coe.mpr j.2
  rw [poly_mod_eq_self_of_lt hlt, coeff_X_pow]; simp [Fin.ext_iff]
lemma mulMat_mul {A1 A2 B : F3Poly} (hB : B ≠ 0) : mulMat (A1 * A2) B = mulMat A1 B * mulMat A2 B := by
  ext i j; simp only [mulMat, Matrix.mul_apply]; set R := (A2 * X ^ j.1) % B
  have heq : (A1 * A2 * X ^ j.1) % B = ∑ k : Fin B.natDegree, C (R.coeff k.1) * ((A1 * X ^ k.1) % B) := by
    rw [mul_assoc A1 A2, mul_comm A1, ← poly_mod_mul_left _ A1 B, mul_comm _ A1]
    conv_lhs => rw [poly_eq_sum_lt (degree_mod_lt_natDegree (A := A2 * X ^ j.1) hB)]
    rw [Finset.mul_sum, poly_mod_finset_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_left_comm, poly_mod_C_mul_left]
  rw [heq, coeff_finset_sum]; exact Finset.sum_congr rfl fun k _ => by rw [coeff_C_mul, mul_comm]
lemma resF3_mod (A B : F3Poly) : resF3 (A % B) B = resF3 A B := by
  unfold resF3 mulDet; split_ifs with hB
  · rfl
  · rw [← poly_mod_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hB)), show C B.leadingCoeff⁻¹ * B = monicNorm B from rfl, mulMat_mod]
lemma resF3_C_mul_left (c : ZMod 3) (A B : F3Poly) : resF3 (C c * A) B = c ^ B.natDegree * resF3 A B := by
  unfold resF3 mulDet; split_ifs with hB
  · simp
  · rw [show mulMat (C c * A) (monicNorm B) = c • mulMat A (monicNorm B) by
      ext i j; simp only [mulMat, Matrix.smul_apply, smul_eq_mul, mul_assoc, poly_mod_C_mul_left, coeff_C_mul],
      Matrix.det_smul, Fintype.card_fin]; congr 1; rw [natDegree_monicNorm]
lemma resF3_mul_left (A1 A2 B : F3Poly) : resF3 (A1 * A2) B = resF3 A1 B * resF3 A2 B := by
  unfold resF3 mulDet; split_ifs with hB
  · simp
  · rw [mulMat_mul (monicNorm_monic hB).ne_zero, Matrix.det_mul]
lemma resF3_C_mul_right {c : ZMod 3} (hc : c ≠ 0) (A B : F3Poly) : resF3 A (C c * B) = resF3 A B := by
  unfold resF3; by_cases hB : B = 0
  · simp [hB]
  · simp only [mul_ne_zero (C_ne_zero.mpr hc) hB, hB, ↓reduceIte, monicNorm_C_mul hc]
lemma resF3_zero_left {B : F3Poly} (hB : 0 < B.natDegree) : resF3 0 B = 0 := by
  have h := resF3_C_mul_left 0 1 B; rwa [map_zero, zero_mul, zero_pow (Nat.ne_of_gt hB), zero_mul] at h
lemma mulDet_one_right (A : F3Poly) : mulDet A 1 = 1 := by
  unfold mulDet; have : IsEmpty (Fin (1 : F3Poly).natDegree) := by rw [natDegree_one]; exact Fin.isEmpty
  exact Matrix.det_isEmpty
lemma resF3_one_right (A : F3Poly) : resF3 A 1 = 1 := by rw [resF3_of_monic monic_one, mulDet_one_right]
/-- Upper-triangular transition matrix for `{1, ..., X^{n-1}, B, ..., B X^{m-1}}`. -/
def polyTriMat (B : F3Poly) (m : ℕ) : Matrix (Fin (B.natDegree + m)) (Fin (B.natDegree + m)) (ZMod 3) :=
  fun i j => if j.1 < B.natDegree then (X ^ j.1 : F3Poly).coeff i.1 else (B * X ^ (j.1 - B.natDegree)).coeff i.1
lemma polyTriMat_det {B : F3Poly} (hB : B.Monic) (m : ℕ) : (polyTriMat B m).det = 1 := by
  have hup : (polyTriMat B m).BlockTriangular id := fun i j hij => by
    change i.1 > j.1 at hij; unfold polyTriMat; split_ifs with hj
    · rw [coeff_X_pow]; simp [Nat.ne_of_gt hij]
    · exact coeff_eq_zero_of_natDegree_lt (by rw [natDegree_mul hB.ne_zero (pow_ne_zero _ X_ne_zero), natDegree_X_pow]; omega)
  rw [Matrix.det_of_isUpperTriangular hup]; apply Finset.prod_eq_one; intro i _; unfold polyTriMat; split_ifs with hi
  · rw [coeff_X_pow]; simp
  · have hdeg : (B * X ^ (i.1 - B.natDegree)).natDegree = i.1 := by
      rw [natDegree_mul hB.ne_zero (pow_ne_zero _ X_ne_zero), natDegree_X_pow]; omega
    conv_lhs => arg 2; rw [← hdeg]
    exact (hB.mul (monic_X_pow (i.1 - B.natDegree))).leadingCoeff
/-- Block-swap permutation of `Fin (n + m)` swapping `[0..n-1]` past `[n..n+m-1]`. -/
def blockSwapPerm (n m : ℕ) : Equiv.Perm (Fin (n + m)) := finRotate (n + m) ^ m
lemma finRotate_pow_apply (N k : ℕ) (i : Fin N) : ((finRotate N ^ k) i).1 = (i.1 + k) % N := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.2]
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]; set j : Fin N := (finRotate N ^ r) i
    obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) j.2))
    have hstep : (finRotate (N' + 1) j).1 = (j.1 + 1) % (N' + 1) := by
      by_cases hlast : j.1 < N'
      · rw [show j = ⟨j.1, by omega⟩ from rfl, finRotate_of_lt hlast]; exact (Nat.mod_eq_of_lt (by omega)).symm
      · rw [show j = ⟨N', Nat.lt_succ_self N'⟩ from Fin.ext (show j.1 = N' by have := j.2; omega), finRotate_last']; simp
    rw [hstep, ih, Nat.mod_add_mod, Nat.add_assoc]
lemma blockSwapPerm_sign (n m : ℕ) : Equiv.Perm.sign (blockSwapPerm n m) = (-1 : ℤˣ) ^ (n * m) := by
  rw [blockSwapPerm, map_pow, sign_finRotate, ← pow_mul]
  by_cases hm : m = 0
  · subst hm; simp
  · rcases (Nat.even_mul_pred_self m).two_dvd with ⟨t, ht⟩
    rw [show (n + m - 1) * m = n * m + 2 * t by rw [show n + m - 1 = n + (m - 1) by omega, add_mul, mul_comm (m - 1), ht],
      pow_add, pow_mul]; norm_num
lemma blockSwapPerm_apply (n m : ℕ) (i : Fin (n + m)) :
    (blockSwapPerm n m i).1 = if i.1 < n then i.1 + m else i.1 - n := by
  rw [blockSwapPerm, finRotate_pow_apply]; split_ifs with h
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [show i.1 + m = (n + m) + (i.1 - n) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
/-- Sylvester matrix `S(A, B)` of columns `A, A X, ..., A X^{n-1}, B, B X, ..., B X^{m-1}`. -/
def sylvMat (A B : F3Poly) : Matrix (Fin (B.natDegree + A.natDegree)) (Fin (B.natDegree + A.natDegree)) (ZMod 3) :=
  fun i j => if j.1 < B.natDegree then (A * X ^ j.1).coeff i.1 else (B * X ^ (j.1 - B.natDegree)).coeff i.1
lemma sylvMat_det_eq_mulMat_det {A B : F3Poly} (hB : B.Monic) : (sylvMat A B).det = (mulMat A B).det := by
  set n := B.natDegree; set m := A.natDegree
  let Q : Matrix (Fin m) (Fin n) (ZMod 3) := fun k j => ((A * X ^ j.1) / B).coeff k.1
  let Mblk : Matrix (Fin (n + m)) (Fin (n + m)) (ZMod 3) :=
    (Matrix.fromBlocks (mulMat A B) 0 Q 1).reindex finSumFinEquiv finSumFinEquiv
  have hfac : sylvMat A B = polyTriMat B m * Mblk := by
    ext i j; rw [Matrix.mul_apply, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    by_cases hj : j.1 < n
    · let j' : Fin n := ⟨j.1, hj⟩; have hj_eq : j = finSumFinEquiv (Sum.inl j') := Fin.ext (by simp [j'])
      have hdiv_deg : ((A * X ^ j'.1) / B).degree < (m : WithBot ℕ) := by
        by_cases hq0 : (A * X ^ j'.1) / B = 0
        · rw [hq0, degree_zero]; exact WithBot.bot_lt_coe m
        · have hA0 : A ≠ 0 := fun h => by subst h; simp at hq0
          have hdeg_bq : (B * ((A * X ^ j'.1) / B)).degree = (A * X ^ j'.1).degree := by
            conv_rhs => rw [← EuclideanDomain.div_add_mod (A * X ^ j'.1) B]
            rw [degree_add_eq_left_of_degree_lt]
            rw [degree_mul, degree_eq_natDegree hB.ne_zero, degree_eq_natDegree hq0]
            exact lt_of_lt_of_le (Polynomial.degree_mod_lt _ hB.ne_zero) (by rw [degree_eq_natDegree hB.ne_zero]; norm_cast; omega)
          rw [degree_mul, degree_eq_natDegree hB.ne_zero, degree_eq_natDegree hq0,
            degree_eq_natDegree (mul_ne_zero hA0 (pow_ne_zero _ X_ne_zero))] at hdeg_bq
          have hle : (A * X ^ j'.1).natDegree ≤ m + j'.1 := by rw [natDegree_mul hA0 (pow_ne_zero _ X_ne_zero), natDegree_X_pow]
          rw [degree_eq_natDegree hq0]; norm_cast at hdeg_bq ⊢; omega
      have hAx : A * X ^ j'.1 = (A * X ^ j'.1) % B + B * ((A * X ^ j'.1) / B) := by
        have := EuclideanDomain.div_add_mod (A * X ^ j'.1) B; rw [add_comm] at this; exact this.symm
      have hjB : j.1 < B.natDegree := hj; conv_lhs => simp only [sylvMat, hjB, ↓reduceIte]
      conv_rhs => rw [hj_eq]; simp only [Mblk, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, mulMat, Q]
      rw [show (A * X ^ j.1) = (A * X ^ j'.1) from rfl, hAx, coeff_add]; congr 1
      · conv_lhs => rw [poly_eq_sum_lt (degree_mod_lt_natDegree hB.ne_zero), coeff_finset_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hr : r.1 < B.natDegree := r.2; rw [coeff_C_mul, mul_comm]
        simp only [polyTriMat, finSumFinEquiv_apply_left, Fin.val_castAdd, hr, ↓reduceIte]; rfl
      · conv_lhs => rw [poly_eq_sum_lt hdiv_deg, Finset.mul_sum, coeff_finset_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_left_comm, coeff_C_mul, mul_comm]
        simp only [polyTriMat, finSumFinEquiv_apply_right, Fin.val_natAdd,
          show ¬(B.natDegree + k.1 < B.natDegree) by omega, ↓reduceIte, show B.natDegree + k.1 - B.natDegree = k.1 by omega]; rfl
    · let j' : Fin m := ⟨j.1 - n, by omega⟩; have hj_eq : j = finSumFinEquiv (Sum.inr j') := Fin.ext (by simp [j']; omega)
      have hjB : ¬(j.1 < B.natDegree) := hj; conv_lhs => simp only [sylvMat, hjB, ↓reduceIte]
      conv_rhs => rw [hj_eq]; simp only [Mblk, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, Matrix.one_apply]
      rw [Finset.sum_eq_single j' (fun k _ hk => by simp [hk]) (fun h => absurd (Finset.mem_univ _) h)]
      simp only [polyTriMat, finSumFinEquiv_apply_right, Fin.val_natAdd, show ¬(B.natDegree + j'.1 < B.natDegree) by omega,
        ↓reduceIte, show B.natDegree + j'.1 - B.natDegree = j.1 - B.natDegree by dsimp only [j', n]; omega, mul_one]
  rw [hfac, Matrix.det_mul, polyTriMat_det hB m, one_mul, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
/-- Block-matrix proof of Quadratic Reciprocity for monic polynomials in `F_3[T]`. -/
lemma resF3_qr_monic {A B : F3Poly} (hA : A.Monic) (hB : B.Monic) :
    mulDet A B = (-1 : ZMod 3) ^ (A.natDegree * B.natDegree) * mulDet B A := by
  unfold mulDet; rw [← sylvMat_det_eq_mulMat_det hB, ← sylvMat_det_eq_mulMat_det hA]
  set n := B.natDegree; set m := A.natDegree; let e : Fin (m + n) ≃ Fin (n + m) := finCongr (add_comm m n)
  let S2 : Matrix (Fin (n + m)) (Fin (n + m)) (ZMod 3) := (sylvMat B A).reindex e e
  have hperm : sylvMat A B = S2.submatrix id (blockSwapPerm n m) := by
    ext i j; simp only [Matrix.submatrix_apply, id_eq, S2, Matrix.reindex_apply, sylvMat, e, finCongr_symm, finCongr_apply, Fin.val_cast]
    have hp := blockSwapPerm_apply n m j
    change (if j.1 < n then (A * X ^ j.1).coeff i.1 else (B * X ^ (j.1 - n)).coeff i.1) =
      if (blockSwapPerm n m j).1 < m then (B * X ^ (blockSwapPerm n m j).1).coeff i.1 else (A * X ^ ((blockSwapPerm n m j).1 - m)).coeff i.1
    by_cases hj : j.1 < n
    · simp only [hj, ↓reduceIte] at hp
      simp only [hj, show ¬((blockSwapPerm n m j).1 < m) by omega, ↓reduceIte, show (blockSwapPerm n m j).1 - m = j.1 by omega]
    · simp only [hj, ↓reduceIte] at hp; simp only [hj, hp, show j.1 - n < m by omega, ↓reduceIte]
  rw [hperm, Matrix.det_permute', blockSwapPerm_sign, Matrix.det_reindex_self]
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg, Int.cast_one]; rw [mul_comm n m]
lemma resF3_mul_right {A B1 B2 : F3Poly} (h1 : B1 ≠ 0) (h2 : B2 ≠ 0) : resF3 A (B1 * B2) = resF3 A B1 * resF3 A B2 := by
  have hm1 := monicNorm_monic h1; have hm2 := monicNorm_monic h2; have h12 := mul_ne_zero h1 h2
  have hmn : monicNorm (B1 * B2) = monicNorm B1 * monicNorm B2 := by unfold monicNorm; rw [leadingCoeff_mul, mul_inv, map_mul]; ring
  by_cases hA : A = 0
  · subst hA; by_cases d1 : B1.natDegree = 0
    · unfold resF3; simp only [h12, h1, h2, ↓reduceIte, hmn, eq_one_of_monic_natDegree_zero hm1 (by rwa [natDegree_monicNorm]), mulDet_one_right, one_mul]
    · by_cases d2 : B2.natDegree = 0
      · unfold resF3; simp only [h12, h1, h2, ↓reduceIte, hmn, eq_one_of_monic_natDegree_zero hm2 (by rwa [natDegree_monicNorm]), mulDet_one_right, mul_one]
      · rw [resF3_zero_left (by rw [natDegree_mul h1 h2]; omega), resF3_zero_left (Nat.pos_of_ne_zero d1), zero_mul]
  · have hAm := monicNorm_monic hA
    conv_lhs => rw [← C_lc_mul_monicNorm hA]
    conv_rhs => rw [← C_lc_mul_monicNorm hA]
    rw [resF3_C_mul_left, resF3_C_mul_left, resF3_C_mul_left, natDegree_mul h1 h2, pow_add]
    have hmon_case : resF3 (monicNorm A) (B1 * B2) = resF3 (monicNorm A) B1 * resF3 (monicNorm A) B2 := by
      unfold resF3; simp only [h12, h1, h2, ↓reduceIte, hmn]
      rw [resF3_qr_monic hAm (hm1.mul hm2), resF3_qr_monic hAm hm1, resF3_qr_monic hAm hm2, hm1.natDegree_mul hm2, mul_add, pow_add]
      unfold mulDet; rw [mulMat_mul hAm.ne_zero, Matrix.det_mul]; ring
    rw [hmon_case]; ring
lemma resF3_ne_zero_iff_isCoprime {A B : F3Poly} (hB : B ≠ 0) : resF3 A B ≠ 0 ↔ IsCoprime A B := by
  have hBm := monicNorm_monic hB
  have hcop_iff : IsCoprime A B ↔ IsCoprime A (monicNorm B) :=
    ⟨fun ⟨u, v, huv⟩ => ⟨u, v * C B.leadingCoeff, by rw [mul_assoc, C_lc_mul_monicNorm hB]; exact huv⟩,
     fun ⟨u, v, huv⟩ => ⟨u, v * C B.leadingCoeff⁻¹, by unfold monicNorm at huv; linear_combination huv⟩⟩
  rw [hcop_iff]; unfold resF3; simp only [hB, ↓reduceIte]; set M := monicNorm B; constructor
  · intro hdet; apply isCoprime_of_no_common_irreducible; intro p hp hpA ⟨q, hq⟩
    have hq0 : q ≠ 0 := fun h => by rw [h, mul_zero] at hq; exact hBm.ne_zero hq
    have hdeg_p : 0 < p.natDegree := by
      by_contra h0; obtain ⟨c, hc⟩ := natDegree_eq_zero.mp (by omega : p.natDegree = 0)
      exact hp.not_isUnit (hc ▸ isUnit_C.mpr (Ne.isUnit fun h => by rw [h, map_zero] at hc; exact hp.ne_zero hc.symm))
    have hres_M : resF3 A M = 0 := by
      rw [hq, resF3_mul_right hp.ne_zero hq0, ← resF3_mod A p, EuclideanDomain.mod_eq_zero.mpr hpA, resF3_zero_left hdeg_p, zero_mul]
    rw [resF3_of_monic hBm] at hres_M; exact hdet hres_M
  · intro ⟨u, v, huv⟩
    have h1 : (u * A) % M = 1 % M := by
      by_cases hMdeg : M.natDegree = 0
      · rw [eq_one_of_monic_natDegree_zero hBm hMdeg, EuclideanDomain.mod_one, EuclideanDomain.mod_one]
      · have h1deg : (1 : F3Poly).degree < M.degree := by
          rw [degree_one, degree_eq_natDegree hBm.ne_zero]; exact WithBot.coe_lt_coe.mpr (Nat.pos_of_ne_zero hMdeg)
        rw [poly_mod_eq_self_of_lt h1deg]; exact poly_mod_eq_of_dvd_sub h1deg ⟨-v, by linear_combination huv⟩
    have hmul : (mulMat u M).det * (mulMat A M).det = 1 := by
      rw [← Matrix.det_mul, ← mulMat_mul hBm.ne_zero, ← mulMat_mod, h1, mulMat_mod, mulMat_one hBm.ne_zero, Matrix.det_one]
    intro h0; unfold mulDet at h0; rw [h0, mul_zero] at hmul; exact zero_ne_one hmul
/-- Constructive well-founded Euclidean recursion for the `F_3[T]` Jacobi symbol (monic `B`). -/
def jacobiF3Monic (A B : F3Poly) : ℤ :=
  if B = 0 then 0 else if B.natDegree = 0 then 1 else
    let R := A % B
    if R = 0 then 0 else
      let R_m := monicNorm R
      (zmod3ToInt R.leadingCoeff) ^ B.natDegree * (-1 : ℤ) ^ (R_m.natDegree * B.natDegree) * jacobiF3Monic B R_m
termination_by B.natDegree
decreasing_by
  rw [natDegree_monicNorm]; have hlt := Polynomial.degree_mod_lt A ‹B ≠ 0›
  rw [degree_eq_natDegree ‹A % B ≠ 0›, degree_eq_natDegree ‹B ≠ 0›] at hlt; exact WithBot.coe_lt_coe.mp hlt
/-- Constructive algebraic Char-3 Jacobi symbol `(A / B)` in `F_3[T]`. -/
def jacobiF3 (A B : F3Poly) : ℤ := if B = 0 then 0 else jacobiF3Monic A (monicNorm B)
/-- Bridge theorem: constructive Euclidean `jacobiF3` equals `zmod3ToInt (resF3 A B)`. -/
theorem jacobiF3Monic_eq_zmod3ToInt_resF3 {B : F3Poly} (hB : B.Monic) (A : F3Poly) :
    jacobiF3Monic A B = zmod3ToInt (resF3 A B) := by
  induction hn : B.natDegree using Nat.strong_induction_on generalizing A B with
  | ind n ih =>
    rw [jacobiF3Monic]; simp only [hB.ne_zero, ↓reduceIte]
    by_cases h0 : B.natDegree = 0
    · simp only [h0, ↓reduceIte]; rw [eq_one_of_monic_natDegree_zero hB h0, resF3_one_right]; rfl
    · simp only [h0, ↓reduceIte]; by_cases hR : A % B = 0
      · simp only [hR, ↓reduceIte]; rw [← resF3_mod, hR, resF3_zero_left (Nat.pos_of_ne_zero h0)]; rfl
      · simp only [hR, ↓reduceIte]; set R := A % B; set R_m := monicNorm R; have hRm := monicNorm_monic hR
        have hlt_deg : R_m.natDegree < n := by
          rw [← hn, natDegree_monicNorm]; have hlt := Polynomial.degree_mod_lt A hB.ne_zero
          rw [degree_eq_natDegree hR, degree_eq_natDegree hB.ne_zero] at hlt; exact WithBot.coe_lt_coe.mp hlt
        change (zmod3ToInt R.leadingCoeff) ^ B.natDegree * (-1 : ℤ) ^ (R_m.natDegree * B.natDegree) * jacobiF3Monic B R_m = _
        rw [ih R_m.natDegree hlt_deg hRm B rfl]
        have hres_step : resF3 A B = R.leadingCoeff ^ B.natDegree * ((-1 : ZMod 3) ^ (R_m.natDegree * B.natDegree) * resF3 B R_m) := by
          conv_lhs => rw [← resF3_mod A B, show A % B = R from rfl, ← C_lc_mul_monicNorm hR, resF3_C_mul_left]
          congr 1; rw [resF3_of_monic hB, resF3_of_monic hRm]; exact resF3_qr_monic hRm hB
        rw [hres_step, zmod3ToInt_mul, zmod3ToInt_mul, zmod3ToInt_pow, zmod3ToInt_pow, show zmod3ToInt (-1) = -1 from rfl, mul_assoc]
theorem jacobiF3_eq_zmod3ToInt_resF3 (A B : F3Poly) : jacobiF3 A B = zmod3ToInt (resF3 A B) := by
  unfold jacobiF3; split_ifs with hB
  · subst hB; simp [resF3, zmod3ToInt]
  · rw [jacobiF3Monic_eq_zmod3ToInt_resF3 (monicNorm_monic hB) A, resF3_of_monic (monicNorm_monic hB)]
    unfold resF3; simp only [hB, ↓reduceIte]
theorem jacobiF3_mod (A B : F3Poly) : jacobiF3 (A % B) B = jacobiF3 A B := by
  rw [jacobiF3_eq_zmod3ToInt_resF3, jacobiF3_eq_zmod3ToInt_resF3, resF3_mod]
theorem jacobiF3_congr {A1 A2 B : F3Poly} (h : B ∣ A1 - A2) : jacobiF3 A1 B = jacobiF3 A2 B := by
  rw [← jacobiF3_mod A1 B, ← jacobiF3_mod A2 B]; congr 1
  by_cases hB : B = 0
  · subst hB; exact sub_eq_zero.mp (zero_dvd_iff.mp h) |> fun heq => by simp [heq]
  · exact poly_mod_eq_of_dvd_sub (Polynomial.degree_mod_lt A2 hB)
      (by simpa [sub_add_sub_cancel] using dvd_add h (⟨A2 / B, by linear_combination -(EuclideanDomain.div_add_mod A2 B)⟩ : B ∣ A2 - A2 % B))
theorem jacobiF3_one_right (A : F3Poly) : jacobiF3 A 1 = 1 := by rw [jacobiF3_eq_zmod3ToInt_resF3, resF3_one_right]; rfl
theorem jacobiF3_zero_left {B : F3Poly} (hB : 0 < B.natDegree) : jacobiF3 0 B = 0 := by rw [jacobiF3_eq_zmod3ToInt_resF3, resF3_zero_left hB]; rfl
theorem jacobiF3_C_mul_left (c : ZMod 3) (A B : F3Poly) : jacobiF3 (C c * A) B = (zmod3ToInt c) ^ B.natDegree * jacobiF3 A B := by
  rw [jacobiF3_eq_zmod3ToInt_resF3, jacobiF3_eq_zmod3ToInt_resF3, resF3_C_mul_left, zmod3ToInt_mul, zmod3ToInt_pow]
theorem jacobiF3_neg_left (A B : F3Poly) : jacobiF3 (-A) B = (-1 : ℤ) ^ B.natDegree * jacobiF3 A B := by
  rw [show -A = C (-1 : ZMod 3) * A by simp, jacobiF3_C_mul_left]; rfl
theorem jacobiF3_C_mul_right {c : ZMod 3} (hc : c ≠ 0) (A B : F3Poly) : jacobiF3 A (C c * B) = jacobiF3 A B := by
  rw [jacobiF3_eq_zmod3ToInt_resF3, jacobiF3_eq_zmod3ToInt_resF3, resF3_C_mul_right hc]
theorem jacobiF3_mul_left (A1 A2 B : F3Poly) : jacobiF3 (A1 * A2) B = jacobiF3 A1 B * jacobiF3 A2 B := by
  rw [jacobiF3_eq_zmod3ToInt_resF3, jacobiF3_eq_zmod3ToInt_resF3, jacobiF3_eq_zmod3ToInt_resF3, resF3_mul_left, zmod3ToInt_mul]
theorem jacobiF3_mul_right {A B1 B2 : F3Poly} (h1 : B1 ≠ 0) (h2 : B2 ≠ 0) : jacobiF3 A (B1 * B2) = jacobiF3 A B1 * jacobiF3 A B2 := by
  rw [jacobiF3_eq_zmod3ToInt_resF3, jacobiF3_eq_zmod3ToInt_resF3, jacobiF3_eq_zmod3ToInt_resF3, resF3_mul_right h1 h2, zmod3ToInt_mul]
theorem jacobiF3_ne_zero_iff_isCoprime {A B : F3Poly} (hB : B ≠ 0) : jacobiF3 A B ≠ 0 ↔ IsCoprime A B := by
  rw [jacobiF3_eq_zmod3ToInt_resF3, ne_eq, zmod3ToInt_eq_zero_iff, ← ne_eq, resF3_ne_zero_iff_isCoprime hB]
theorem jacobiF3_sq {A B : F3Poly} (hcop : IsCoprime A B) (hB : B ≠ 0) : jacobiF3 (A ^ 2) B = 1 := by
  rw [sq, jacobiF3_mul_left, ← sq, jacobiF3_eq_zmod3ToInt_resF3]; exact zmod3ToInt_sq_of_ne_zero ((resF3_ne_zero_iff_isCoprime hB).mpr hcop)
theorem jacobiF3_sq_self {A B : F3Poly} (hcop : IsCoprime A B) (hB : B ≠ 0) : jacobiF3 A B * jacobiF3 A B = 1 := by
  rw [← jacobiF3_mul_left, ← sq]; exact jacobiF3_sq hcop hB
theorem jacobiF3_cube (A B : F3Poly) : jacobiF3 (A ^ 3) B = jacobiF3 A B := by
  rw [pow_three, jacobiF3_mul_left, jacobiF3_mul_left, ← pow_three, jacobiF3_eq_zmod3ToInt_resF3, zmod3ToInt_cube]
/-- Exact Polynomial Quadratic Reciprocity for monic polynomials in `F_3[T]`. -/
theorem jacobiF3_qr {A B : F3Poly} (hA : A.Monic) (hB : B.Monic) :
    jacobiF3 A B = (-1 : ℤ) ^ (A.natDegree * B.natDegree) * jacobiF3 B A := by
  rw [jacobiF3_eq_zmod3ToInt_resF3, jacobiF3_eq_zmod3ToInt_resF3, resF3_of_monic hB, resF3_of_monic hA,
    resF3_qr_monic hA hB, zmod3ToInt_mul, zmod3ToInt_pow]; rfl
/-- Exact Polynomial Quadratic Reciprocity for arbitrary nonzero `A, B ∈ F_3[T]`. -/
theorem jacobiF3_qr_general {A B : F3Poly} (hA : A ≠ 0) (hB : B ≠ 0) :
    jacobiF3 A B = (zmod3ToInt A.leadingCoeff) ^ B.natDegree *
      (zmod3ToInt B.leadingCoeff) ^ A.natDegree * (-1 : ℤ) ^ (A.natDegree * B.natDegree) * jacobiF3 B A := by
  have h1 : jacobiF3 A B = (zmod3ToInt A.leadingCoeff) ^ B.natDegree * jacobiF3 (monicNorm A) (monicNorm B) := by
    conv_lhs => rw [← C_lc_mul_monicNorm hA]
    rw [jacobiF3_C_mul_left]; exact congrArg _ (jacobiF3_C_mul_right (inv_ne_zero (leadingCoeff_ne_zero.mpr hB)) _ _).symm
  have h2 : jacobiF3 B A = (zmod3ToInt B.leadingCoeff) ^ A.natDegree * jacobiF3 (monicNorm B) (monicNorm A) := by
    conv_lhs => rw [← C_lc_mul_monicNorm hB]
    rw [jacobiF3_C_mul_left]; exact congrArg _ (jacobiF3_C_mul_right (inv_ne_zero (leadingCoeff_ne_zero.mpr hA)) _ _).symm
  have hsq : ((zmod3ToInt B.leadingCoeff) ^ A.natDegree) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, zmod3ToInt_sq_of_ne_zero (leadingCoeff_ne_zero.mpr hB), one_pow]
  rw [h1, h2, jacobiF3_qr (monicNorm_monic hA) (monicNorm_monic hB), natDegree_monicNorm, natDegree_monicNorm]
  linear_combination -(zmod3ToInt A.leadingCoeff) ^ B.natDegree * (-1 : ℤ) ^ (A.natDegree * B.natDegree) *
    jacobiF3 (monicNorm B) (monicNorm A) * hsq
/-- Algebraic Zero-Sign Reciprocity: for monic `A` of even degree and any nonzero `B`, `(A / B) = (B / A)`. -/
theorem jacobiF3_qr_even_left {A B : F3Poly} (hA : A.Monic) (heven : Even A.natDegree) (hB : B ≠ 0) :
    jacobiF3 A B = jacobiF3 B A := by
  rw [jacobiF3_qr_general hA.ne_zero hB, hA.leadingCoeff, show zmod3ToInt 1 = 1 from rfl, one_pow, one_mul]
  rcases heven with ⟨k, hk⟩
  rw [show (zmod3ToInt B.leadingCoeff) ^ A.natDegree = 1 by
      rw [hk, ← two_mul, pow_mul, zmod3ToInt_sq_of_ne_zero (leadingCoeff_ne_zero.mpr hB), one_pow],
    show (-1 : ℤ) ^ (A.natDegree * B.natDegree) = 1 by rw [hk, ← two_mul, mul_assoc, pow_mul]; norm_num, one_mul, one_mul]
/-- Euler-criterion evaluation of the Legendre symbol on a monic irreducible `P ∈ F_3[T]`. -/
def jacobiF3_euler (A P : F3Poly) : ℤ := zmod3ToInt ((A ^ ((3 ^ P.natDegree - 1) / 2) % P).coeff 0)
lemma resF3_eq_algebra_norm {P : F3Poly} (hPm : P.Monic) (hPi : Irreducible P) (A : F3Poly) :
    resF3 A P = Algebra.norm (ZMod 3) (AdjoinRoot.mk P A) := by
  have : Fact (Irreducible P) := ⟨hPi⟩; let pb := AdjoinRoot.powerBasis hPm.ne_zero
  have hdim : pb.dim = P.natDegree := AdjoinRoot.powerBasis_dim hPm.ne_zero
  rw [Algebra.norm_eq_matrix_det pb.basis, resF3_of_monic hPm]; unfold mulDet
  let e : Fin pb.dim ≃ Fin P.natDegree := finCongr hdim
  rw [← Matrix.det_reindex_self e (Algebra.leftMulMatrix pb.basis (AdjoinRoot.mk P A))]; congr 1; ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Algebra.leftMulMatrix_eq_repr_mul, e, finCongr_symm, finCongr_apply, mulMat]
  have hprod : AdjoinRoot.mk P A * pb.basis (Fin.cast hdim.symm j) = AdjoinRoot.mk P ((A * X ^ j.1) % P) := by
    rw [pb.basis_eq_pow, AdjoinRoot.powerBasis_gen, Fin.val_cast, show AdjoinRoot.root P = AdjoinRoot.mk P X from rfl, ← map_pow, ← map_mul]
    exact AdjoinRoot.mk_eq_mk.mpr ⟨A * X ^ j.1 / P, by linear_combination -(EuclideanDomain.div_add_mod (A * X ^ j.1) P)⟩
  have hsum : AdjoinRoot.mk P ((A * X ^ j.1) % P) = ∑ k : Fin pb.dim, (((A * X ^ j.1) % P).coeff k.1) • pb.basis k := by
    conv_lhs => rw [poly_eq_sum_lt (degree_mod_lt_natDegree hPm.ne_zero), map_sum]
    rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, pb.basis_eq_pow, AdjoinRoot.powerBasis_gen]; simp [e, Algebra.smul_def, AdjoinRoot.algebraMap_eq]
  have hfs : ∀ (s : Finset (Fin pb.dim)) (f : Fin pb.dim → Fin pb.dim →₀ ZMod 3),
      (∑ k ∈ s, f k) (Fin.cast hdim.symm i) = ∑ k ∈ s, f k (Fin.cast hdim.symm i) := fun s f => by
    induction s using Finset.induction_on with | empty => simp | insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]
  rw [hprod, hsum, map_sum, hfs, Finset.sum_eq_single (Fin.cast hdim.symm i)
    (fun k _ hk => by rw [map_smul, pb.basis.repr_self]; simp [hk]) (fun h => absurd (Finset.mem_univ _) h)]
  rw [map_smul, pb.basis.repr_self]; simp
/-- For monic irreducible `P ∈ F_3[T]`, `A ^ ((3 ^ deg P - 1) / 2) % P = C (resF3 A P)`. -/
theorem pow_euler_mod_eq_C_resF3 {P : F3Poly} (hPm : P.Monic) (hPi : Irreducible P) (A : F3Poly) :
    A ^ ((3 ^ P.natDegree - 1) / 2) % P = C (resF3 A P) := by
  have : Fact (Irreducible P) := ⟨hPi⟩; let pb := AdjoinRoot.powerBasis hPm.ne_zero
  have : Module.Finite (ZMod 3) (AdjoinRoot P) := pb.finite
  have : Finite (AdjoinRoot P) := Module.finite_of_finite (ZMod 3)
  have hcard : Nat.card (AdjoinRoot P) = 3 ^ P.natDegree := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 3), Nat.card_zmod, pb.finrank, AdjoinRoot.powerBasis_dim hPm.ne_zero]
  have hnorm := FiniteField.algebraMap_norm_eq_pow (K := ZMod 3) (x := AdjoinRoot.mk P A)
  rw [hcard, Nat.card_zmod, ← resF3_eq_algebra_norm hPm hPi A] at hnorm
  have hd : 0 < P.natDegree := by by_contra h0; exact hPi.not_isUnit (eq_one_of_monic_natDegree_zero hPm (by omega) ▸ isUnit_one)
  refine poly_mod_eq_of_dvd_sub (by rw [degree_eq_natDegree hPm.ne_zero]; exact lt_of_le_of_lt degree_C_le (WithBot.coe_lt_coe.mpr hd)) ?_
  rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow]
  change (AdjoinRoot.mk P A) ^ ((3 ^ P.natDegree - 1) / 2) - algebraMap (ZMod 3) (AdjoinRoot P) (resF3 A P) = 0
  rw [hnorm, sub_self]
/-- Legendre Agreement on Irreducibles: `jacobiF3 A P = jacobiF3_euler A P`. -/
theorem jacobiF3_eq_euler {P : F3Poly} (hPm : P.Monic) (hPi : Irreducible P) (A : F3Poly) :
    jacobiF3 A P = jacobiF3_euler A P := by
  unfold jacobiF3_euler; rw [pow_euler_mod_eq_C_resF3 hPm hPi A, coeff_C_zero, jacobiF3_eq_zmod3ToInt_resF3]

end JacobiAndReciprocity

/-! ## Section 4: Stickelberger Parity Bridge, Unfactored Legendrification & Zero-Sign Form A -/
section UnfactoredLegendrification
/-- Characteristic-3 polynomial Möbius function: `(-1)^ω(F)` for squarefree nonzero `F`, else `0`. -/
def mobiusF3 (F : F3Poly) : ℤ := if Squarefree F ∧ F ≠ 0 then (-1 : ℤ) ^ (normalizedFactors F).card else 0
lemma monic_eq_of_associated {P Q : F3Poly} (hP : P.Monic) (hQ : Q.Monic) (h : Associated P Q) : P = Q := by
  rcases h with ⟨u, hu⟩; obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hlc := congrArg Polynomial.leadingCoeff hu
  rw [leadingCoeff_mul, hP.leadingCoeff, one_mul, hQ.leadingCoeff, ← hc, leadingCoeff_C] at hlc
  simpa [← hc, hlc] using hu
lemma prime_dvd_multiset_prod {p : F3Poly} (hp : Prime p) {s : Multiset F3Poly} (h : p ∣ s.prod) : ∃ Q ∈ s, p ∣ Q := by
  induction s using Multiset.induction_on with
  | empty => exact absurd (isUnit_of_dvd_one h) hp.not_isUnit
  | cons a t ih =>
    rw [Multiset.prod_cons] at h
    exact (hp.dvd_or_dvd h).elim (fun ha => ⟨a, Multiset.mem_cons_self a t, ha⟩)
      (fun ht => let ⟨Q, hQ, hpQ⟩ := ih ht; ⟨Q, Multiset.mem_cons_of_mem hQ, hpQ⟩)
lemma monic_of_mem_normalizedFactors {B P : F3Poly} (hP : P ∈ normalizedFactors B) : P.Monic := by
  rw [← normalize_normalized_factor P hP]; exact Polynomial.monic_normalize (irreducible_of_normalized_factor P hP).ne_zero
lemma monic_multiset_prod {s : Multiset F3Poly} (hs : ∀ P ∈ s, P.Monic) : s.prod.Monic := by
  induction s using Multiset.induction_on with
  | empty => exact monic_one
  | cons a t ih => rw [Multiset.prod_cons]; exact (hs a (Multiset.mem_cons_self a t)).mul (ih fun P hP => hs P (Multiset.mem_cons_of_mem hP))
lemma prod_normalizedFactors_eq_of_monic {B : F3Poly} (hB : B.Monic) : (normalizedFactors B).prod = B :=
  monic_eq_of_associated (monic_multiset_prod fun _ hP => monic_of_mem_normalizedFactors hP) hB (prod_normalizedFactors hB.ne_zero)
lemma nodup_normalizedFactors_of_squarefree {F : F3Poly} (hF0 : F ≠ 0) (hFsf : Squarefree F) :
    (normalizedFactors F).Nodup := by
  rw [Multiset.nodup_iff_count_le_one]; intro P; by_contra hgt
  have h2 : 2 ≤ (normalizedFactors F).count P := by omega
  have hP := irreducible_of_normalized_factor P (Multiset.count_pos.mp (Nat.lt_of_lt_of_le (by norm_num) h2))
  have hle : Multiset.replicate 2 P ≤ normalizedFactors F := Multiset.le_iff_count.mpr fun Q => by
    rw [Multiset.count_replicate]; split_ifs with hq
    · subst hq; exact h2
    · exact Nat.zero_le _
  have hP2 : P * P ∣ F := by
    have := dvd_trans (Multiset.prod_dvd_prod_of_le hle) (prod_normalizedFactors hF0).dvd
    rwa [Multiset.prod_replicate, sq] at this
  exact hP.not_isUnit (hFsf P hP2)
/-- Multiplicative factorization of `jacobiF3` over the irreducible factors of any monic `B`. -/
theorem unfactored_legendrification_factors {B : F3Poly} (hB : B.Monic) (A : F3Poly) :
    jacobiF3 A B = ((normalizedFactors B).map (fun P => jacobiF3 A P)).prod := by
  have haux : ∀ s : Multiset F3Poly, (∀ P ∈ s, P.Monic) → jacobiF3 A s.prod = (s.map (fun P => jacobiF3 A P)).prod := fun s hs => by
    induction s using Multiset.induction_on with
    | empty => simp [jacobiF3_one_right]
    | cons a t ih =>
      rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
        jacobiF3_mul_right (hs a (Multiset.mem_cons_self a t)).ne_zero
          (monic_multiset_prod fun P hP => hs P (Multiset.mem_cons_of_mem hP)).ne_zero,
        ih fun P hP => hs P (Multiset.mem_cons_of_mem hP)]
  conv_lhs => rw [← prod_normalizedFactors_eq_of_monic hB]
  exact haux _ fun _ hP => monic_of_mem_normalizedFactors hP
lemma char3_sub_pow_three {K : Type*} [CommRing K] [Algebra (ZMod 3) K] (x y : K) (k : ℕ) :
    (x - y) ^ (3 ^ k) = x ^ (3 ^ k) - y ^ (3 ^ k) := by
  have h3 : (3 : K) = 0 := by rw [← map_ofNat (algebraMap (ZMod 3) K) 3, show (3 : ZMod 3) = 0 by decide, map_zero]
  have hc : ∀ u v : K, (u - v) ^ 3 = u ^ 3 - v ^ 3 := fun u v => by
    rw [show (u - v) ^ 3 = u ^ 3 - v ^ 3 + 3 * (u * v ^ 2 - u ^ 2 * v) by ring, h3, zero_mul, add_zero]
  induction k with | zero => simp | succ r ih => rw [pow_succ, pow_mul, ih, hc, ← pow_mul, ← pow_mul, ← pow_succ]
lemma char3_aeval_pow_three {K : Type*} [CommRing K] [Algebra (ZMod 3) K] (f : F3Poly) (x : K) (k : ℕ) :
    aeval (x ^ (3 ^ k)) f = (aeval x f) ^ (3 ^ k) := by
  have h3 : (3 : K) = 0 := by rw [← map_ofNat (algebraMap (ZMod 3) K) 3, show (3 : ZMod 3) = 0 by decide, map_zero]
  have hc : ∀ u v : K, (u + v) ^ 3 = u ^ 3 + v ^ 3 := fun u v => by
    rw [show (u + v) ^ 3 = u ^ 3 + v ^ 3 + 3 * (u ^ 2 * v + u * v ^ 2) by ring, h3, zero_mul, add_zero]
  have hstep : ∀ y : K, aeval (y ^ 3) f = (aeval y f) ^ 3 := fun y => by
    induction f using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, hc]
    | monomial n a => simp only [aeval_monomial, mul_pow]; rw [← map_pow, zmod3_cube, ← pow_mul, mul_comm 3 n, pow_mul]
  induction k with | zero => simp | succ r ih => rw [pow_succ, pow_mul, hstep, ih, ← pow_mul, ← pow_succ]
/-- Vandermonde-Frobenius sign identity via `Matrix.det_vandermonde` and `sign_finRotate`. -/
lemma vandermonde_frob_product {K : Type*} [Field K] [Algebra (ZMod 3) K]
    {d : ℕ} (hd : 0 < d) (v : Fin d → K) (φ : K ≃ₐ[ZMod 3] K)
    (hφ_pow : ∀ x, φ x = x ^ 3) (hv_rot : ∀ i : Fin d, φ (v i) = v (finRotate d i))
    (hv_inj : Function.Injective v) :
    (∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, (v i - v j)) = (-1 : K) ^ (d * (d - 1) / 2 + d - 1) := by
  have hcard_ioi : ∑ i : Fin d, (Finset.Ioi i).card = d * (d - 1) / 2 := by
    simp_rw [Fin.card_Ioi]
    have hsum : (∑ i : Fin d, (d - 1 - i.1)) = ∑ k ∈ Finset.range d, k :=
      Finset.sum_bij (fun i _ => d - 1 - i.1) (fun i _ => Finset.mem_range.mpr (by omega))
        (fun a _ b _ h => Fin.ext (by omega))
        (fun k hk => ⟨⟨d - 1 - k, by have := Finset.mem_range.mp hk; omega⟩, Finset.mem_univ _, by
          have := Finset.mem_range.mp hk; dsimp only; omega⟩) (fun _ _ => rfl)
    rw [hsum, Finset.sum_range_id]
  have hprod_split : (∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, (v i - v j)) =
      (-1 : K) ^ (d * (d - 1) / 2) * (Matrix.vandermonde v).det ^ 2 := by
    have h1 : (∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, (v i - v j)) =
        (∏ i : Fin d, ∏ j ∈ Finset.Iio i, (v i - v j)) * (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (v i - v j)) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ => ?_
      rw [show Finset.univ.erase i = Finset.Iio i ∪ Finset.Ioi i by
        ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Iio, Finset.mem_Ioi]; exact ne_iff_lt_or_gt,
        Finset.prod_union (Finset.disjoint_left.mpr fun j hj1 hj2 => not_lt_of_gt (Finset.mem_Ioi.mp hj2) (Finset.mem_Iio.mp hj1))]
    have h2 : (∏ i : Fin d, ∏ j ∈ Finset.Iio i, (v i - v j)) = (Matrix.vandermonde v).det := by
      rw [Matrix.det_vandermonde, Finset.prod_sigma', Finset.prod_sigma']
      exact Finset.prod_bij (fun p _ => ⟨p.2, p.1⟩)
        (fun p hp => by simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Iio, Finset.mem_Ioi] at hp ⊢; exact hp)
        (fun a _ b _ h => by cases a; cases b; simp only [Sigma.mk.injEq, heq_eq_eq] at h; exact Sigma.ext h.2 (heq_of_eq h.1))
        (fun p hp => ⟨⟨p.2, p.1⟩, by simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Iio, Finset.mem_Ioi] at hp ⊢; exact hp, rfl⟩)
        (fun _ _ => rfl)
    have h3 : (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (v i - v j)) = (-1 : K) ^ (d * (d - 1) / 2) * (Matrix.vandermonde v).det := by
      rw [Matrix.det_vandermonde, ← hcard_ioi, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_; rw [← Finset.prod_neg]; exact Finset.prod_congr rfl fun j _ => by ring
    rw [h1, h2, h3, sq]; ring
  have hmap : φ.mapMatrix (Matrix.vandermonde v) = (Matrix.vandermonde v).submatrix (finRotate d) id := by
    ext i j; simp [Matrix.vandermonde, map_pow, hv_rot]
  have hdet_cube : (Matrix.vandermonde v).det ^ 3 = (-1 : K) ^ (d - 1) * (Matrix.vandermonde v).det := by
    rw [← hφ_pow, AlgEquiv.map_det, hmap, Matrix.det_permute, sign_finRotate]
    simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg, Int.cast_one]
  have hdet_sq : (Matrix.vandermonde v).det ^ 2 = (-1 : K) ^ (d - 1) :=
    mul_right_cancel₀ (Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj) (by rw [← pow_succ, hdet_cube])
  rw [hprod_split, hdet_sq, ← pow_add, show d * (d - 1) / 2 + (d - 1) = d * (d - 1) / 2 + d - 1 by omega]
/-- Discriminant-norm sign of a monic irreducible `P ∈ F_3[T]` of degree `d`. -/
lemma jacobiF3_deriv_irreducible {P : F3Poly} (hPm : P.Monic) (hPi : Irreducible P) :
    jacobiF3 (derivative P) P = (-1 : ℤ) ^ (P.natDegree * (P.natDegree - 1) / 2 + P.natDegree - 1) := by
  set d := P.natDegree
  have hd : 0 < d := by by_contra h0; exact hPi.not_isUnit (eq_one_of_monic_natDegree_zero hPm (by omega) ▸ isUnit_one)
  have : Fact (Irreducible P) := ⟨hPi⟩
  let K := AdjoinRoot P; let α : K := AdjoinRoot.root P; let pb := AdjoinRoot.powerBasis hPm.ne_zero
  have : Module.Finite (ZMod 3) K := pb.finite
  have hfin : Module.finrank (ZMod 3) K = d := by rw [pb.finrank, AdjoinRoot.powerBasis_dim hPm.ne_zero]
  have : Finite K := Module.finite_of_finite (ZMod 3); let : Fintype K := Fintype.ofFinite K
  have hα_frob : α ^ (3 ^ d) = α := by
    rw [show 3 ^ d = Fintype.card K by rw [Fintype.card_eq_nat_card, Module.natCard_eq_pow_finrank (K := ZMod 3), Nat.card_zmod, hfin]]
    exact FiniteField.pow_card α
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) K
  have hφ1 : ∀ x : K, φ x = x ^ 3 := fun x => by simp [φ]
  have hφ_pow : ∀ k : ℕ, ∀ x : K, (φ ^ k) x = x ^ (3 ^ k) := fun k x => by
    induction k generalizing x with
    | zero => simp | succ m ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hφ1, ← pow_mul, ← pow_succ]
  let v : Fin d → K := fun i => α ^ (3 ^ i.1)
  have hv_rot : ∀ i : Fin d, φ (v i) = v (finRotate d i) := fun i => by
    dsimp only [v]; rw [hφ1, ← pow_mul, ← pow_succ]
    have hrot := finRotate_pow_apply d 1 i; rw [pow_one] at hrot; rw [hrot]
    by_cases hlt : i.1 + 1 < d
    · rw [Nat.mod_eq_of_lt hlt]
    · rw [show i.1 + 1 = d by omega, Nat.mod_self, pow_zero, pow_one, hα_frob]
  have hv_inj : Function.Injective v := fun a b hab => by
    have hbij := FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod 3) K
    have heq_alg : φ ^ a.1 = φ ^ b.1 := by
      ext x; obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
      rw [← AdjoinRoot.aeval_eq, hφ_pow, hφ_pow, ← char3_aeval_pow_three, ← char3_aeval_pow_three]; exact congrArg (aeval · f) hab
    have hfin_eq : (⟨a.1, by rw [hfin]; exact a.2⟩ : Fin (Module.finrank (ZMod 3) K)) = ⟨b.1, by rw [hfin]; exact b.2⟩ := hbij.1 heq_alg
    exact Fin.ext (congrArg (Fin.val (n := Module.finrank (ZMod 3) K)) hfin_eq)
  have hP_factor : P.map (algebraMap (ZMod 3) K) = ∏ j : Fin d, (X - C (v j)) := by
    have hdvd : (∏ j : Fin d, (X - C (v j))) ∣ P.map (algebraMap (ZMod 3) K) :=
      Finset.prod_dvd_of_coprime (fun i _ j _ hij => isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ (sub_ne_zero.mpr fun h => hij (hv_inj h))))
        (fun j _ => by rw [dvd_iff_isRoot, IsRoot, eval_map, ← aeval_def]; dsimp only [v]
                       rw [char3_aeval_pow_three, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_pow (by positivity)])
    rcases hdvd with ⟨u, hu⟩
    have hprod_mon : (∏ j : Fin d, (X - C (v j))).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
    have hP_mon : (P.map (algebraMap (ZMod 3) K)).Monic := hPm.map _
    have hu_ne : u ≠ 0 := fun h => by rw [h, mul_zero] at hu; exact hP_mon.ne_zero hu
    have hu_deg : u.natDegree = 0 := by
      have hdeg := congrArg Polynomial.natDegree hu
      rw [natDegree_map_eq_of_injective (algebraMap (ZMod 3) K).injective, natDegree_mul hprod_mon.ne_zero hu_ne,
        natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _] at hdeg
      simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hdeg; omega
    have hu_mon : u.Monic := by
      have hlc := congrArg Polynomial.leadingCoeff hu; rw [hP_mon.leadingCoeff, leadingCoeff_mul, hprod_mon.leadingCoeff, one_mul] at hlc; exact hlc.symm
    rw [hu, eq_one_of_monic_natDegree_zero hu_mon hu_deg, mul_one]
  let i0 : Fin d := ⟨0, hd⟩
  have hderiv_eval : AdjoinRoot.mk P (derivative P) = ∏ j ∈ Finset.univ.erase i0, (v i0 - v j) := by
    have hv0 : v i0 = α := by simp [v, i0]
    have h1 := congrArg (fun q => Polynomial.eval α (derivative q)) hP_factor
    rw [Polynomial.derivative_map, eval_map, ← aeval_def, AdjoinRoot.aeval_eq] at h1
    rw [h1, Polynomial.derivative_prod_finset, ← Polynomial.coe_evalRingHom, map_sum, Finset.sum_eq_single i0
      (fun a _ ha0 => by simp only [Polynomial.coe_evalRingHom, eval_mul, eval_prod]
                         rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm ha0, Finset.mem_univ i0⟩) (by simp [hv0]), zero_mul])
      (fun h => absurd (Finset.mem_univ i0) h)]; simp [hv0]
  have hnorm_eq : algebraMap (ZMod 3) K (resF3 (derivative P) P) = (-1 : K) ^ (d * (d - 1) / 2 + d - 1) := by
    rw [resF3_eq_algebra_norm hPm hPi, FiniteField.algebraMap_norm_eq_prod_pow, hfin, Nat.card_zmod, hderiv_eval]
    have hφ_rot : ∀ (k : ℕ) (j : Fin d), (v j) ^ (3 ^ k) = v ((finRotate d ^ k) j) := fun k j => by
      rw [← hφ_pow]; induction k with
      | zero => simp | succ m ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hv_rot, pow_succ', Equiv.Perm.mul_apply]
    have hbi : (∏ k ∈ Finset.range d, (∏ j ∈ Finset.univ.erase i0, (v i0 - v j)) ^ (3 ^ k)) =
        ∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, (v i - v j) := by
      rw [← Fin.prod_univ_eq_prod_range]; refine Finset.prod_congr rfl fun i _ => ?_; rw [← Finset.prod_pow]
      have hrot_i0 : (finRotate d ^ i.1) i0 = i := Fin.ext (by rw [finRotate_pow_apply]; simp [i0, Nat.mod_eq_of_lt i.2])
      exact Finset.prod_bij (fun j _ => (finRotate d ^ i.1) j)
        (fun j hj => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hj).1 ((finRotate d ^ i.1).injective (h.trans hrot_i0.symm)), Finset.mem_univ _⟩)
        (fun _ _ _ _ h => (finRotate d ^ i.1).injective h)
        (fun b hb => ⟨(finRotate d ^ i.1).symm b, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hb).1 (by rw [← hrot_i0, ← h, Equiv.apply_symm_apply]), Finset.mem_univ _⟩, Equiv.apply_symm_apply _ _⟩)
        (fun j _ => by rw [char3_sub_pow_three, hφ_rot, hφ_rot, hrot_i0])
    rw [hbi]; exact vandermonde_frob_product hd v φ hφ1 hv_rot hv_inj
  have hres : resF3 (derivative P) P = (-1 : ZMod 3) ^ (d * (d - 1) / 2 + d - 1) :=
    (algebraMap (ZMod 3) K).injective (by rw [hnorm_eq, map_pow, map_neg, map_one])
  rw [jacobiF3_eq_zmod3ToInt_resF3, hres, zmod3ToInt_pow]; rfl
/-- Stickelberger Parity Theorem: `(F' / F) = (-1)^(n + n*(n-1)/2) * mobiusF3 F` for squarefree monic `F`. -/
theorem stickelberger_parity {F : F3Poly} (hFm : F.Monic) (hFsf : Squarefree F) :
    jacobiF3 (derivative F) F = (-1 : ℤ) ^ (F.natDegree + F.natDegree * (F.natDegree - 1) / 2) * mobiusF3 F := by
  have haux : ∀ s : Multiset F3Poly, s.Nodup → (∀ P ∈ s, P.Monic ∧ Irreducible P) →
      jacobiF3 (derivative s.prod) s.prod =
        (-1 : ℤ) ^ (s.prod.natDegree + s.prod.natDegree * (s.prod.natDegree - 1) / 2) * (-1 : ℤ) ^ s.card := by
    intro s; induction s using Multiset.induction_on with
    | empty => intro _ _; simp [jacobiF3_one_right]
    | cons P t ih =>
      intro hnodup hall; rw [Multiset.nodup_cons] at hnodup
      have hP := hall P (Multiset.mem_cons_self P t)
      have ht_all : ∀ Q ∈ t, Q.Monic ∧ Irreducible Q := fun Q hQ => hall Q (Multiset.mem_cons_of_mem hQ)
      have ht_mon := monic_multiset_prod fun Q hQ => (ht_all Q hQ).1
      rw [Multiset.prod_cons, Multiset.card_cons, derivative_mul, jacobiF3_mul_right hP.1.ne_zero ht_mon.ne_zero]
      have h1 : jacobiF3 (derivative P * t.prod + P * derivative t.prod) P = jacobiF3 (derivative P) P * jacobiF3 t.prod P := by
        rw [← jacobiF3_mul_left]; exact jacobiF3_congr ⟨derivative t.prod, by ring⟩
      have h2 : jacobiF3 (derivative P * t.prod + P * derivative t.prod) t.prod = jacobiF3 P t.prod * jacobiF3 (derivative t.prod) t.prod := by
        rw [← jacobiF3_mul_left]; exact jacobiF3_congr ⟨derivative P, by ring⟩
      have hcop : IsCoprime t.prod P := isCoprime_of_no_common_irreducible fun q hq hqt hqP => by
        obtain ⟨Q, hQt, hPQ⟩ := prime_dvd_multiset_prod hP.2.prime ((hq.associated_of_dvd hP.2 hqP).dvd_iff_dvd_left.mp hqt)
        exact hnodup.1 ((monic_eq_of_associated hP.1 (ht_all Q hQt).1 (hP.2.associated_of_dvd (ht_all Q hQt).2 hPQ)) ▸ hQt)
      have hcross : jacobiF3 t.prod P * jacobiF3 P t.prod = (-1 : ℤ) ^ (t.prod.natDegree * P.natDegree) := by
        rw [jacobiF3_qr ht_mon hP.1, mul_assoc, jacobiF3_sq_self hcop.symm ht_mon.ne_zero, mul_one]
      rw [h1, h2, mul_assoc, ← mul_assoc (jacobiF3 t.prod P), hcross,
        jacobiF3_deriv_irreducible hP.1 hP.2, ih hnodup.2 ht_all, hP.1.natDegree_mul ht_mon]
      set a := P.natDegree; set b := t.prod.natDegree
      have ha : 1 ≤ a := by by_contra h0; exact hP.2.not_isUnit (eq_one_of_monic_natDegree_zero hP.1 (by omega) ▸ isUnit_one)
      have hsum_tri : (a + b) * (a + b - 1) / 2 = a * (a - 1) / 2 + b * (b - 1) / 2 + a * b := by
        have htri : ∀ m : ℕ, 2 * (m * (m - 1) / 2) = m * (m - 1) := fun m => Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
        have hprod : (a + b) * (a + b - 1) = a * (a - 1) + b * (b - 1) + 2 * (a * b) := by
          obtain ⟨a', ha'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0); rw [ha']
          rcases b with _ | b'
          · simp
          · rw [Nat.succ_eq_add_one, show a' + 1 + (b' + 1) - 1 = a' + b' + 1 by omega,
              show a' + 1 - 1 = a' by omega, show b' + 1 - 1 = b' by omega]; ring
        have := htri (a + b); have := htri a; have := htri b; omega
      have hneg_eq : (-1 : ℤ) ^ (a * (a - 1) / 2 + a - 1) * (-1 : ℤ) ^ (b * a) * (-1 : ℤ) ^ (b + b * (b - 1) / 2) =
          (-1 : ℤ) ^ (a + b + (a + b) * (a + b - 1) / 2) * (-1 : ℤ) := by
        have hprod1 : (-1 : ℤ) ^ ((a * (a - 1) / 2 + a - 1) + b * a + (b + b * (b - 1) / 2)) *
            (-1 : ℤ) ^ ((a + b) + (a + b) * (a + b - 1) / 2 + 1) = 1 := by
          rw [← pow_add, show (a * (a - 1) / 2 + a - 1) + b * a + (b + b * (b - 1) / 2) + ((a + b) + (a + b) * (a + b - 1) / 2 + 1) =
            2 * (a * (a - 1) / 2 + b * (b - 1) / 2 + a * b + a + b) by rw [hsum_tri, mul_comm b a]; omega, pow_mul]; norm_num
        have hsq : ((-1 : ℤ) ^ ((a + b) + (a + b) * (a + b - 1) / 2 + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [← pow_add, ← pow_add, ← pow_succ]
        linear_combination (-1 : ℤ) ^ ((a + b) + (a + b) * (a + b - 1) / 2 + 1) * hprod1 -
          (-1 : ℤ) ^ ((a * (a - 1) / 2 + a - 1) + b * a + (b + b * (b - 1) / 2)) * hsq
      rw [← mul_assoc, ← mul_assoc, hneg_eq, pow_succ]; ring
  have hspec := haux (normalizedFactors F) (nodup_normalizedFactors_of_squarefree hFm.ne_zero hFsf)
    fun P hP => ⟨monic_of_mem_normalizedFactors hP, irreducible_of_normalized_factor P hP⟩
  rw [prod_normalizedFactors_eq_of_monic hFm] at hspec; unfold mobiusF3; simp [hFsf, hFm.ne_zero, hspec]
/-- Explicit Stickelberger-Jacobi sign factor `ε(F', n) ∈ {-1, 1}`. -/
def epsSign (dF : F3Poly) (n : ℕ) : ℤ := (-1 : ℤ) ^ (n + n * (n - 1) / 2 + n * dF.natDegree) * (zmod3ToInt dF.leadingCoeff) ^ n
/-- Unfactored Legendrification Theorem: for monic `F ∈ F_3[T]` with `derivative F ≠ 0`,
`mobiusF3 F = epsSign (derivative F) F.natDegree * jacobiF3 F (derivative F)`. -/
theorem unfactored_legendrification {F : F3Poly} (hFm : F.Monic) (hdF : derivative F ≠ 0) :
    mobiusF3 F = epsSign (derivative F) F.natDegree * jacobiF3 F (derivative F) := by
  by_cases hsf : Squarefree F
  · have hst := stickelberger_parity hFm hsf
    have hqr := jacobiF3_qr_general hdF hFm.ne_zero
    rw [hFm.leadingCoeff, show zmod3ToInt 1 = 1 from rfl, one_pow, mul_one] at hqr; rw [hqr] at hst
    have hsign_sq : ((-1 : ℤ) ^ (F.natDegree + F.natDegree * (F.natDegree - 1) / 2)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    unfold epsSign; rw [pow_add, mul_comm F.natDegree (derivative F).natDegree]
    linear_combination -((-1 : ℤ) ^ (F.natDegree + F.natDegree * (F.natDegree - 1) / 2)) * hst - mobiusF3 F * hsign_sq
  · have hjac0 : jacobiF3 F (derivative F) = 0 := by
      by_contra hne; exact hsf ((squarefree_iff_isCoprime_deriv F).mpr ((jacobiF3_ne_zero_iff_isCoprime hdF).mp hne))
    unfold mobiusF3; simp [hsf, hjac0]
lemma Fprime_dvd_f3Combine_sub_A0 (F0 F1 F2 : F3Poly) : Fprime F1 F2 ∣ f3Combine F0 F1 F2 - A0 F0 F2 :=
  ⟨X, by unfold f3Combine A0 Fprime; rw [show F0 ^ 3 + X * F1 ^ 3 + X ^ 2 * F2 ^ 3 - (F0 ^ 3 - X ^ 2 * F2 ^ 3) =
    X * F1 ^ 3 + 2 * (X ^ 2 * F2 ^ 3) by ring, poly_two_eq_neg_one]; ring⟩
lemma Fprime_dvd_f3Combine_sub_B0 (F0 F1 F2 : F3Poly) : Fprime F1 F2 ∣ f3Combine F0 F1 F2 - B0 F0 F1 :=
  ⟨-X, by unfold f3Combine B0 Fprime; rw [show F0 ^ 3 + X * F1 ^ 3 + X ^ 2 * F2 ^ 3 - (F0 ^ 3 - X * F1 ^ 3) =
    2 * (X * F1 ^ 3) + X ^ 2 * F2 ^ 3 by ring, poly_two_eq_neg_one]; ring⟩
theorem unfactored_legendrification_A0 {F0 F1 F2 : F3Poly} (hFm : (f3Combine F0 F1 F2).Monic) (hdF : Fprime F1 F2 ≠ 0) :
    mobiusF3 (f3Combine F0 F1 F2) = epsSign (Fprime F1 F2) (f3Combine F0 F1 F2).natDegree * jacobiF3 (A0 F0 F2) (Fprime F1 F2) := by
  have hd : derivative (f3Combine F0 F1 F2) = Fprime F1 F2 := deriv_f3Combine F0 F1 F2
  rw [unfactored_legendrification hFm (hd ▸ hdF), hd]; exact congrArg _ (jacobiF3_congr (Fprime_dvd_f3Combine_sub_A0 F0 F1 F2))
theorem unfactored_legendrification_B0 {F0 F1 F2 : F3Poly} (hFm : (f3Combine F0 F1 F2).Monic) (hdF : Fprime F1 F2 ≠ 0) :
    mobiusF3 (f3Combine F0 F1 F2) = epsSign (Fprime F1 F2) (f3Combine F0 F1 F2).natDegree * jacobiF3 (B0 F0 F1) (Fprime F1 F2) := by
  have hd : derivative (f3Combine F0 F1 F2) = Fprime F1 F2 := deriv_f3Combine F0 F1 F2
  rw [unfactored_legendrification hFm (hd ▸ hdF), hd]; exact congrArg _ (jacobiF3_congr (Fprime_dvd_f3Combine_sub_B0 F0 F1 F2))
/-- Pure degree-dependent sign `eps3m m = (-1)^(3m + 3m*(3m-1)/2)` for `F ∈ M_{3m}`. -/
def eps3m (m : ℕ) : ℤ := (-1 : ℤ) ^ (3 * m + 3 * m * (3 * m - 1) / 2)
lemma eps3m_sq (m : ℕ) : eps3m m * eps3m m = 1 := by unfold eps3m; rw [← sq, ← pow_mul, mul_comm, pow_mul]; norm_num
lemma deg_lt_cube_bound {P : F3Poly} {m r : ℕ} (hP : P.degree < (m : WithBot ℕ)) (hr : r ≤ 2) :
    (X ^ r * P ^ 3).degree < ((3 * m : ℕ) : WithBot ℕ) := by
  by_cases hP0 : P = 0
  · subst hP0; rw [zero_pow (by norm_num : 3 ≠ 0), mul_zero, degree_zero]; exact WithBot.bot_lt_coe _
  · rw [degree_eq_natDegree hP0] at hP; have hm : P.natDegree < m := WithBot.coe_lt_coe.mp hP
    rw [degree_eq_natDegree (mul_ne_zero (pow_ne_zero r X_ne_zero) (pow_ne_zero 3 hP0)),
      natDegree_mul (pow_ne_zero r X_ne_zero) (pow_ne_zero 3 hP0), natDegree_X_pow, natDegree_pow]
    exact_mod_cast (by omega : r + 3 * P.natDegree < 3 * m)
lemma cube_add_monic_deg {F0 Q : F3Poly} {m : ℕ} (h0m : F0.Monic) (h0d : F0.natDegree = m)
    (hQ : Q.degree < ((3 * m : ℕ) : WithBot ℕ)) : (F0 ^ 3 + Q).Monic ∧ (F0 ^ 3 + Q).natDegree = 3 * m := by
  have hcube : (F0 ^ 3).Monic ∧ (F0 ^ 3).natDegree = 3 * m := ⟨h0m.pow 3, by rw [natDegree_pow, h0d]⟩
  have hlt : Q.degree < (F0 ^ 3).degree := by rw [degree_eq_natDegree hcube.1.ne_zero, hcube.2]; exact hQ
  exact ⟨hcube.1.add_of_left hlt, by rw [natDegree_add_eq_left_of_degree_lt hlt, hcube.2]⟩
lemma f3Combine_monic_deg {F0 F1 F2 : F3Poly} {m : ℕ} (h0m : F0.Monic) (h0d : F0.natDegree = m)
    (h1 : F1.degree < (m : WithBot ℕ)) (h2 : F2.degree < (m : WithBot ℕ)) :
    (f3Combine F0 F1 F2).Monic ∧ (f3Combine F0 F1 F2).natDegree = 3 * m := by
  rw [show f3Combine F0 F1 F2 = F0 ^ 3 + (X ^ 1 * F1 ^ 3 + X ^ 2 * F2 ^ 3) by unfold f3Combine; ring]
  exact cube_add_monic_deg h0m h0d (lt_of_le_of_lt (degree_add_le _ _) (max_lt (deg_lt_cube_bound h1 (by norm_num)) (deg_lt_cube_bound h2 (by norm_num))))
lemma A0_monic_deg {F0 F2 : F3Poly} {m : ℕ} (h0m : F0.Monic) (h0d : F0.natDegree = m)
    (h2 : F2.degree < (m : WithBot ℕ)) : (A0 F0 F2).Monic ∧ (A0 F0 F2).natDegree = 3 * m := by
  rw [show A0 F0 F2 = F0 ^ 3 + -(X ^ 2 * F2 ^ 3) by unfold A0; ring]
  exact cube_add_monic_deg h0m h0d (by rw [degree_neg]; exact deg_lt_cube_bound h2 (by norm_num))
lemma B0_monic_deg {F0 F1 : F3Poly} {m : ℕ} (h0m : F0.Monic) (h0d : F0.natDegree = m)
    (h1 : F1.degree < (m : WithBot ℕ)) : (B0 F0 F1).Monic ∧ (B0 F0 F1).natDegree = 3 * m := by
  rw [show B0 F0 F1 = F0 ^ 3 + -(X ^ 1 * F1 ^ 3) by unfold B0; ring]
  exact cube_add_monic_deg h0m h0d (by rw [degree_neg]; exact deg_lt_cube_bound h1 (by norm_num))
lemma mobiusF3_eq_eps3m_of_congr {F0 F1 F2 M : F3Poly} {m : ℕ} (hm : 0 < m)
    (hF : (f3Combine F0 F1 F2).Monic ∧ (f3Combine F0 F1 F2).natDegree = 3 * m)
    (hM : M.Monic ∧ M.natDegree = 3 * m) (hcongr : Fprime F1 F2 ∣ f3Combine F0 F1 F2 - M) :
    mobiusF3 (f3Combine F0 F1 F2) = eps3m m * jacobiF3 (Fprime F1 F2) M := by
  by_cases hdF : Fprime F1 F2 = 0
  · have hns : ¬ Squarefree (f3Combine F0 F1 F2) := by
      rw [squarefree_iff_isCoprime_deriv, deriv_f3Combine, show F1 ^ 3 - X * F2 ^ 3 = Fprime F1 F2 from rfl, hdF, isCoprime_zero_right]
      intro hu; have := natDegree_eq_zero_of_isUnit hu; omega
    unfold mobiusF3; simp only [hns, false_and, ↓reduceIte, hdF, jacobiF3_zero_left (by omega : 0 < M.natDegree), mul_zero]
  · have hd : derivative (f3Combine F0 F1 F2) = Fprime F1 F2 := deriv_f3Combine F0 F1 F2
    rw [unfactored_legendrification hF.1 (hd ▸ hdF), hd, hF.2, jacobiF3_congr hcongr,
      jacobiF3_qr_general hM.1.ne_zero hdF, hM.1.leadingCoeff, show zmod3ToInt 1 = 1 from rfl, one_pow, one_mul, hM.2]
    unfold epsSign eps3m; rw [pow_add]
    have hsq1 : ((-1 : ℤ) ^ (3 * m * (Fprime F1 F2).natDegree)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hsq2 : ((zmod3ToInt (Fprime F1 F2).leadingCoeff) ^ (3 * m)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, zmod3ToInt_sq_of_ne_zero (leadingCoeff_ne_zero.mpr hdF), one_pow]
    linear_combination (-1 : ℤ) ^ (3 * m + 3 * m * (3 * m - 1) / 2) * jacobiF3 (Fprime F1 F2) M *
      (((zmod3ToInt (Fprime F1 F2).leadingCoeff) ^ (3 * m)) ^ 2 * hsq1 + hsq2)
/-- Universal Reciprocity-Flipped Legendrification on `M_{3m}` (100% of `M_{3m}`, even if `F' = 0`). -/
theorem mobiusF3_eq_eps3m_jacobiF3_A0 {F0 F1 F2 : F3Poly} {m : ℕ} (hm : 0 < m)
    (h0m : F0.Monic) (h0d : F0.natDegree = m) (h1 : F1.degree < (m : WithBot ℕ)) (h2 : F2.degree < (m : WithBot ℕ)) :
    mobiusF3 (f3Combine F0 F1 F2) = eps3m m * jacobiF3 (Fprime F1 F2) (A0 F0 F2) :=
  mobiusF3_eq_eps3m_of_congr hm (f3Combine_monic_deg h0m h0d h1 h2) (A0_monic_deg h0m h0d h2) (Fprime_dvd_f3Combine_sub_A0 F0 F1 F2)
theorem mobiusF3_eq_eps3m_jacobiF3_B0 {F0 F1 F2 : F3Poly} {m : ℕ} (hm : 0 < m)
    (h0m : F0.Monic) (h0d : F0.natDegree = m) (h1 : F1.degree < (m : WithBot ℕ)) (h2 : F2.degree < (m : WithBot ℕ)) :
    mobiusF3 (f3Combine F0 F1 F2) = eps3m m * jacobiF3 (Fprime F1 F2) (B0 F0 F1) :=
  mobiusF3_eq_eps3m_of_congr hm (f3Combine_monic_deg h0m h0d h1 h2) (B0_monic_deg h0m h0d h1) (Fprime_dvd_f3Combine_sub_B0 F0 F1 F2)
/-- **Zero-Sign Reciprocity Form A** (100% of `M_{3m}`, zero exceptions):
`mobiusF3 F * mobiusF3 (F + h0^3) = jacobiF3 (F1^3 - T F2^3) (A0(F0, F2) * A0(F0 + h0, F2))`. -/
theorem zero_sign_reciprocity_formA {F0 F1 F2 h0 : F3Poly} {m : ℕ} (hm : 0 < m)
    (h0m : F0.Monic) (h0d : F0.natDegree = m) (h1 : F1.degree < (m : WithBot ℕ))
    (h2 : F2.degree < (m : WithBot ℕ)) (hh : h0.degree < (m : WithBot ℕ)) :
    mobiusF3 (f3Combine F0 F1 F2) * mobiusF3 (f3Combine (F0 + h0) F1 F2) =
      jacobiF3 (Fprime F1 F2) (A0 F0 F2 * A0 (F0 + h0) F2) := by
  have hh_lt : h0.degree < F0.degree := by rw [degree_eq_natDegree h0m.ne_zero, h0d]; exact hh
  have h0'm := h0m.add_of_left hh_lt; have h0'd : (F0 + h0).natDegree = m := by rw [natDegree_add_eq_left_of_degree_lt hh_lt, h0d]
  rw [mobiusF3_eq_eps3m_jacobiF3_A0 hm h0m h0d h1 h2, mobiusF3_eq_eps3m_jacobiF3_A0 hm h0'm h0'd h1 h2,
    jacobiF3_mul_right (A0_monic_deg h0m h0d h2).1.ne_zero (A0_monic_deg h0'm h0'd h2).1.ne_zero]
  linear_combination jacobiF3 (Fprime F1 F2) (A0 F0 F2) * jacobiF3 (Fprime F1 F2) (A0 (F0 + h0) F2) * eps3m_sq m

end UnfactoredLegendrification

/-! ## Section 5: Frobenius-Cyclic Trinity Syzygies & CRT Degree-1 Linearizations -/
section FrobeniusTrinityCRT
/-- **F1-Syzygy**: `(F0 F1 - T F2^2)^3 = F0^3 F'(F1, F2) + T F2^3 A_0(F0, F2)` in `F_3[T]`. -/
theorem f1_syzygy (F0 F1 F2 : F3Poly) : (F0 * F1 - X * F2 ^ 2) ^ 3 = F0 ^ 3 * Fprime F1 F2 + X * F2 ^ 3 * A0 F0 F2 := by
  rw [poly_sub_cube]; unfold Fprime A0; ring
/-- **F2-Syzygy**: `(F1^2 - F0 F2)^3 = F1^3 F'(F1, F2) - F2^3 B_0(F0, F1)` in `F_3[T]`. -/
theorem f2_syzygy (F0 F1 F2 : F3Poly) : (F1 ^ 2 - F0 * F2) ^ 3 = F1 ^ 3 * Fprime F1 F2 - F2 ^ 3 * B0 F0 F1 := by
  rw [poly_sub_cube]; unfold Fprime B0; ring
/-- Two-modulus CRT degree-1 linearization for `jacobiF3`. -/
theorem crt_linearize_two {M1 M2 : F3Poly} (h1 : M1 ≠ 0) (h2 : M2 ≠ 0) (hcop : IsCoprime M1 M2) (r1 r2 : F3Poly) :
    ∃ R : F3Poly, ∀ Y : F3Poly, jacobiF3 (Y - r1) M1 * jacobiF3 (Y - r2) M2 = jacobiF3 (Y - R) (M1 * M2) := by
  rcases hcop with ⟨e1, e2, he⟩; refine ⟨r1 * (e2 * M2) + r2 * (e1 * M1), fun Y => ?_⟩
  rw [jacobiF3_mul_right h1 h2]; congr 1
  · exact jacobiF3_congr ⟨e1 * (r2 - r1), by linear_combination r1 * he⟩
  · exact jacobiF3_congr ⟨e2 * (r1 - r2), by linear_combination r2 * he⟩
/-- Three-modulus CRT degree-1 linearization for `jacobiF3`. -/
theorem crt_linearize_three {M1 M2 M3 : F3Poly} (h1 : M1 ≠ 0) (h2 : M2 ≠ 0) (h3 : M3 ≠ 0)
    (h12 : IsCoprime M1 M2) (h13 : IsCoprime M1 M3) (h23 : IsCoprime M2 M3) (r1 r2 r3 : F3Poly) :
    ∃ R : F3Poly, ∀ Y : F3Poly,
      jacobiF3 (Y - r1) M1 * jacobiF3 (Y - r2) M2 * jacobiF3 (Y - r3) M3 = jacobiF3 (Y - R) (M1 * M2 * M3) := by
  obtain ⟨R12, hR12⟩ := crt_linearize_two h1 h2 h12 r1 r2
  obtain ⟨R, hR⟩ := crt_linearize_two (mul_ne_zero h1 h2) h3 (h13.mul_left h23) R12 r3
  exact ⟨R, fun Y => by rw [hR12 Y, hR Y]⟩
/-- Frobenius cube-root surjectivity modulo any squarefree nonzero `M ∈ F_3[T]`. -/
theorem exists_frob_cbrt_mod {M : F3Poly} (hMsf : Squarefree M) (hM0 : M ≠ 0) (C_poly : F3Poly) :
    ∃ Γ : F3Poly, M ∣ Γ ^ 3 - C_poly := by
  set d := M.natDegree; let toP : (Fin d → ZMod 3) → F3Poly := fun c => ∑ i : Fin d, C (c i) * X ^ i.1
  let f : (Fin d → ZMod 3) → (Fin d → ZMod 3) := fun c i => ((toP c) ^ 3 % M).coeff i.1
  have hmod_ext : ∀ A B : F3Poly, (∀ i : Fin d, (A % M).coeff i.1 = (B % M).coeff i.1) → A % M = B % M := fun A B h => by
    ext k; by_cases hk : k < d
    · exact h ⟨k, hk⟩
    · have hle : (d : WithBot ℕ) ≤ (k : WithBot ℕ) := WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hk)
      rw [coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (degree_mod_lt_natDegree hM0) hle),
        coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (degree_mod_lt_natDegree hM0) hle)]
  have hdeg_toP : ∀ c : Fin d → ZMod 3, (toP c).degree < (d : WithBot ℕ) := fun c =>
    lt_of_le_of_lt (degree_sum_le _ _) ((Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun i _ =>
      lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (WithBot.coe_lt_coe.mpr i.2))
  have hf_inj : Function.Injective f := fun c1 c2 h => by
    have hdvd3 : M ∣ (toP c1 - toP c2) ^ 3 := by
      rw [poly_sub_cube]; exact ⟨(toP c1) ^ 3 / M - (toP c2) ^ 3 / M, by
        linear_combination -(EuclideanDomain.div_add_mod ((toP c1) ^ 3) M - EuclideanDomain.div_add_mod ((toP c2) ^ 3) M) + hmod_ext _ _ (congrFun h)⟩
    have hdvd1 : M ∣ toP c1 - toP c2 := by
      have haux : ∀ s : Multiset F3Poly, s.Nodup → (∀ Q ∈ s, Q.Monic ∧ Irreducible Q ∧ Q ∣ toP c1 - toP c2) → s.prod ∣ toP c1 - toP c2 := fun s => by
        induction s using Multiset.induction_on with
        | empty => intro _ _; exact one_dvd _
        | cons Q t iht =>
          intro hnd hQall; rw [Multiset.nodup_cons] at hnd; rw [Multiset.prod_cons]
          have hQ := hQall Q (Multiset.mem_cons_self Q t)
          have hcop : IsCoprime Q t.prod := isCoprime_of_no_common_irreducible fun p hp hpQ hpt => by
            obtain ⟨R, hRt, hpR⟩ := prime_dvd_multiset_prod hp.prime hpt
            have hR := hQall R (Multiset.mem_cons_of_mem hRt)
            exact hnd.1 ((monic_eq_of_associated hQ.1 hR.1 ((hp.associated_of_dvd hQ.2.1 hpQ).symm.trans (hp.associated_of_dvd hR.2.1 hpR))) ▸ hRt)
          exact hcop.mul_dvd hQ.2.2 (iht hnd.2 fun R hR => hQall R (Multiset.mem_cons_of_mem hR))
      exact dvd_trans (prod_normalizedFactors hM0).symm.dvd
        (haux _ (nodup_normalizedFactors_of_squarefree hM0 hMsf) fun Q hQ =>
          ⟨monic_of_mem_normalizedFactors hQ, irreducible_of_normalized_factor Q hQ,
            (irreducible_of_normalized_factor Q hQ).prime.dvd_of_dvd_pow (dvd_trans (dvd_of_mem_normalizedFactors hQ) hdvd3)⟩)
    have hzero : toP c1 - toP c2 = 0 := by
      by_contra hne; have hle := natDegree_le_of_dvd hdvd1 hne
      have hlt := lt_of_le_of_lt (degree_sub_le _ _) (max_lt (hdeg_toP c1) (hdeg_toP c2))
      rw [degree_eq_natDegree hne] at hlt; have hlt' : (toP c1 - toP c2).natDegree < d := WithBot.coe_lt_coe.mp hlt; dsimp only [d] at hlt'; omega
    funext i; have hci : (toP c1).coeff i.1 = (toP c2).coeff i.1 := sub_eq_zero.mp (by rw [← coeff_sub, hzero, coeff_zero])
    have hc : ∀ c : Fin d → ZMod 3, (toP c).coeff i.1 = c i := fun c => by
      simp only [toP, coeff_finset_sum, coeff_C_mul, coeff_X_pow]
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [show i.1 ≠ j.1 from fun h => hj (Fin.ext h.symm)])
        (fun h => absurd (Finset.mem_univ _) h)]; simp
    rwa [hc c1, hc c2] at hci
  obtain ⟨c, hc⟩ := Finite.surjective_of_injective hf_inj (fun i => (C_poly % M).coeff i.1)
  exact ⟨toP c, (toP c) ^ 3 / M - C_poly / M, by
    linear_combination -(EuclideanDomain.div_add_mod ((toP c) ^ 3) M - EuclideanDomain.div_add_mod C_poly M) + hmod_ext _ _ (congrFun hc)⟩
/-- Single-modulus `F1`-fiber linearization (works for `M = A0` and `T^2`-reduced `M = A0 / X^2`). -/
theorem jacobiF3_Fprime_div_A0_linearize {F0 F2 M : F3Poly} (hM0 : M ≠ 0) (hMdvd : M ∣ A0 F0 F2) (hcop : IsCoprime F0 M) :
    ∃ r : F3Poly, ∀ F1 : F3Poly, jacobiF3 (Fprime F1 F2) M = jacobiF3 (F1 - r) M := by
  rcases hcop with ⟨u, v, huv⟩; refine ⟨X * F2 ^ 2 * u, fun F1 => ?_⟩
  have hsyz : M ∣ F0 ^ 3 * Fprime F1 F2 - (F0 * F1 - X * F2 ^ 2) ^ 3 := by
    rw [show F0 ^ 3 * Fprime F1 F2 - (F0 * F1 - X * F2 ^ 2) ^ 3 = -(X * F2 ^ 3) * A0 F0 F2 by linear_combination -(f1_syzygy F0 F1 F2)]
    exact dvd_mul_of_dvd_right hMdvd _
  have hJ : jacobiF3 F0 M * jacobiF3 (Fprime F1 F2) M = jacobiF3 F0 M * jacobiF3 (F1 - X * F2 ^ 2 * u) M := by
    calc jacobiF3 F0 M * jacobiF3 (Fprime F1 F2) M = jacobiF3 (F0 ^ 3 * Fprime F1 F2) M := by rw [jacobiF3_mul_left, jacobiF3_cube]
      _ = jacobiF3 ((F0 * F1 - X * F2 ^ 2) ^ 3) M := jacobiF3_congr hsyz
      _ = jacobiF3 (F0 * (F1 - X * F2 ^ 2 * u)) M := by rw [jacobiF3_cube]; exact jacobiF3_congr ⟨-(X * F2 ^ 2 * v), by linear_combination X * F2 ^ 2 * huv⟩
      _ = jacobiF3 F0 M * jacobiF3 (F1 - X * F2 ^ 2 * u) M := jacobiF3_mul_left _ _ _
  linear_combination jacobiF3 F0 M * hJ + (jacobiF3 (F1 - X * F2 ^ 2 * u) M - jacobiF3 (Fprime F1 F2) M) * jacobiF3_sq_self (⟨u, v, huv⟩ : IsCoprime F0 M) hM0
/-- Single-modulus `F2`-fiber linearization via `f2_syzygy`. -/
theorem jacobiF3_Fprime_B0_linearize {F0 F1 : F3Poly} (hB0 : B0 F0 F1 ≠ 0)
    (hcop0 : IsCoprime F0 (B0 F0 F1)) (hcop1 : IsCoprime F1 (B0 F0 F1)) :
    ∃ s : F3Poly, ∀ F2 : F3Poly, jacobiF3 (Fprime F1 F2) (B0 F0 F1) = jacobiF3 (-F0 * F1) (B0 F0 F1) * jacobiF3 (F2 - s) (B0 F0 F1) := by
  rcases hcop0 with ⟨u, v, huv⟩; refine ⟨F1 ^ 2 * u, fun F2 => ?_⟩; set M := B0 F0 F1
  have hJ : jacobiF3 F1 M * jacobiF3 (Fprime F1 F2) M = jacobiF3 (-F0) M * jacobiF3 (F2 - F1 ^ 2 * u) M := by
    calc jacobiF3 F1 M * jacobiF3 (Fprime F1 F2) M = jacobiF3 (F1 ^ 3 * Fprime F1 F2) M := by rw [jacobiF3_mul_left, jacobiF3_cube]
      _ = jacobiF3 ((F1 ^ 2 - F0 * F2) ^ 3) M := jacobiF3_congr ⟨F2 ^ 3, by linear_combination -(f2_syzygy F0 F1 F2)⟩
      _ = jacobiF3 ((-F0) * (F2 - F1 ^ 2 * u)) M := by rw [jacobiF3_cube]; exact jacobiF3_congr ⟨F1 ^ 2 * v, by linear_combination -(F1 ^ 2 * huv)⟩
      _ = jacobiF3 (-F0) M * jacobiF3 (F2 - F1 ^ 2 * u) M := jacobiF3_mul_left _ _ _
  rw [jacobiF3_mul_left]; linear_combination jacobiF3 F1 M * hJ - jacobiF3 (Fprime F1 F2) M * jacobiF3_sq_self hcop1 hB0
/-- Single-modulus `F0`-fiber linearization via Frobenius cube root `Γ`. -/
theorem jacobiF3_A0_Fprime_linearize {F1 F2 : F3Poly} (hcop : IsCoprime F1 F2) (hFp0 : Fprime F1 F2 ≠ 0) :
    ∃ Γ : F3Poly, ∀ F0 : F3Poly, jacobiF3 (A0 F0 F2) (Fprime F1 F2) = jacobiF3 (F0 - Γ) (Fprime F1 F2) := by
  obtain ⟨Γ, hΓ⟩ := exists_frob_cbrt_mod (isCoprime_deriv_Fprime hcop) hFp0 (X ^ 2 * F2 ^ 3)
  exact ⟨Γ, fun F0 => by rw [jacobiF3_congr (A2 := (F0 - Γ) ^ 3) (by rw [poly_sub_cube]; unfold A0; simpa [sub_sub_sub_cancel_left] using hΓ), jacobiF3_cube]⟩
lemma isCoprime_F0_A0 {F0 F2 : F3Poly} (h : IsCoprime F0 (X * F2)) : IsCoprime F0 (A0 F0 F2) :=
  isCoprime_of_no_common_irreducible fun p hp hp0 hpA =>
    have hpt : p ∣ X ^ 2 * F2 ^ 3 := by simpa [A0] using dvd_sub (dvd_pow hp0 (by norm_num : 3 ≠ 0)) hpA
    hp.not_isUnit (h.isUnit_of_dvd' hp0 ((hp.prime.dvd_or_dvd hpt).elim
      (fun hpx => dvd_mul_of_dvd_left (hp.prime.dvd_of_dvd_pow hpx) F2) (fun hp2 => dvd_mul_of_dvd_right (hp.prime.dvd_of_dvd_pow hp2) X)))
lemma isCoprime_F0_F1_B0 {F0 F1 : F3Poly} (h : IsCoprime F0 (X * F1)) : IsCoprime F0 (B0 F0 F1) ∧ IsCoprime F1 (B0 F0 F1) :=
  ⟨isCoprime_of_no_common_irreducible fun p hp hp0 hpB =>
    have hpt : p ∣ X * F1 ^ 3 := by simpa [B0] using dvd_sub (dvd_pow hp0 (by norm_num : 3 ≠ 0)) hpB
    hp.not_isUnit (h.isUnit_of_dvd' hp0 ((hp.prime.dvd_or_dvd hpt).elim (fun hpx => dvd_mul_of_dvd_left hpx F1) (fun hp1 => dvd_mul_of_dvd_right (hp.prime.dvd_of_dvd_pow hp1) X))),
   isCoprime_of_no_common_irreducible fun p hp hp1 hpB =>
    hp.not_isUnit (h.isUnit_of_dvd' (hp.prime.dvd_of_dvd_pow (by simpa [B0] using dvd_add hpB (dvd_mul_of_dvd_right (dvd_pow hp1 (by norm_num : 3 ≠ 0)) X))) (dvd_mul_of_dvd_right hp1 X))⟩
lemma monic_add_lt {F0 c : F3Poly} {m : ℕ} (h0m : F0.Monic) (h0d : F0.natDegree = m)
    (hc : c.degree < (m : WithBot ℕ)) : (F0 + c).Monic ∧ (F0 + c).natDegree = m := by
  have hlt : c.degree < F0.degree := by rw [degree_eq_natDegree h0m.ne_zero, h0d]; exact hc
  exact ⟨h0m.add_of_left hlt, by rw [natDegree_add_eq_left_of_degree_lt hlt, h0d]⟩
lemma monic_two_X_pow_sub {F0 : F3Poly} {m : ℕ} (h0m : F0.Monic) (h0d : F0.natDegree = m) :
    (2 * X ^ m - F0).Monic ∧ (2 * X ^ m - F0).natDegree = m := by
  have hsub_lt : (X ^ m - F0).degree < (m : WithBot ℕ) := by
    by_cases h0 : X ^ m - F0 = 0
    · rw [h0, degree_zero]; exact WithBot.bot_lt_coe m
    · rw [degree_eq_natDegree h0]; norm_cast; by_contra hge
      have hle := le_trans (natDegree_sub_le (X ^ m : F3Poly) F0) (max_le (by rw [natDegree_X_pow]) (by rw [h0d]))
      have heq : (X ^ m - F0).natDegree = m := by omega
      have hne := leadingCoeff_ne_zero.mpr h0; rw [leadingCoeff, heq] at hne
      exact hne (by rw [coeff_sub, coeff_X_pow_self, show F0.coeff m = F0.leadingCoeff by rw [leadingCoeff, h0d], h0m.leadingCoeff, sub_self])
  rw [show 2 * X ^ m - F0 = X ^ m + (X ^ m - F0) by ring]
  exact monic_add_lt (monic_X_pow m) (natDegree_X_pow (R := ZMod 3) m) hsub_lt
lemma deg_one_lt {m : ℕ} (hm : 0 < m) : (1 : F3Poly).degree < (m : WithBot ℕ) := by rw [degree_one]; exact WithBot.coe_lt_coe.mpr hm
lemma deg_add_one_lt {F : F3Poly} {m : ℕ} (hm : 0 < m) (h : F.degree < (m : WithBot ℕ)) : (F + 1).degree < (m : WithBot ℕ) :=
  lt_of_le_of_lt (degree_add_le _ _) (max_lt h (deg_one_lt hm))
lemma f3Combine_add_one (F0 F1 F2 : F3Poly) : f3Combine F0 F1 F2 + 1 = f3Combine (F0 + 1) F1 F2 := by unfold f3Combine; rw [poly_add_cube]; ring
lemma f3Combine_add_X (F0 F1 F2 : F3Poly) : f3Combine F0 F1 F2 + X = f3Combine F0 (F1 + 1) F2 := by unfold f3Combine; rw [poly_add_cube]; ring
lemma f3Combine_add_X2 (F0 F1 F2 : F3Poly) : f3Combine F0 F1 F2 + X ^ 2 = f3Combine F0 F1 (F2 + 1) := by unfold f3Combine; rw [poly_add_cube]; ring
lemma crt_2pt_f2_aux {F0 F1 G0 G1 : F3Poly} {m : ℕ} (hm : 0 < m)
    (h0m : F0.Monic) (h0d : F0.natDegree = m) (h1 : F1.degree < (m : WithBot ℕ))
    (hGm : G0.Monic) (hGd : G0.natDegree = m) (hG1 : G1.degree < (m : WithBot ℕ))
    (hcop0 : IsCoprime F0 (X * F1)) (hcop1 : IsCoprime G0 (X * G1)) (hcopB : IsCoprime (B0 F0 F1) (B0 G0 G1)) :
    ∃ R : F3Poly, ∀ F2 : F3Poly, F2.degree < (m : WithBot ℕ) →
      mobiusF3 (f3Combine F0 F1 F2) * mobiusF3 (f3Combine G0 G1 F2) =
        jacobiF3 (-F0 * F1) (B0 F0 F1) * jacobiF3 (-G0 * G1) (B0 G0 G1) * jacobiF3 (F2 - R) (B0 F0 F1 * B0 G0 G1) := by
  have hB0 := (B0_monic_deg h0m h0d h1).1.ne_zero; have hB1 := (B0_monic_deg hGm hGd hG1).1.ne_zero
  obtain ⟨s0, hs0⟩ := jacobiF3_Fprime_B0_linearize hB0 (isCoprime_F0_F1_B0 hcop0).1 (isCoprime_F0_F1_B0 hcop0).2
  obtain ⟨s1, hs1⟩ := jacobiF3_Fprime_B0_linearize hB1 (isCoprime_F0_F1_B0 hcop1).1 (isCoprime_F0_F1_B0 hcop1).2
  obtain ⟨R, hR⟩ := crt_linearize_two hB0 hB1 hcopB s0 s1
  refine ⟨R, fun F2 h2 => ?_⟩
  rw [mobiusF3_eq_eps3m_jacobiF3_B0 hm h0m h0d h1 h2, mobiusF3_eq_eps3m_jacobiF3_B0 hm hGm hGd hG1 h2, hs0 F2, hs1 F2, ← hR F2]
  linear_combination jacobiF3 (-F0 * F1) (B0 F0 F1) * jacobiF3 (-G0 * G1) (B0 G0 G1) *
    jacobiF3 (F2 - s0) (B0 F0 F1) * jacobiF3 (F2 - s1) (B0 G0 G1) * eps3m_sq m
/-- **1. 2-Point Cube Shift `(0, 1)` CRT Degree-1 Linearization (`F1`-fiber, zero sign)**. -/
theorem crt_2pt_cube_f1 {F0 F2 : F3Poly} {m : ℕ} (hm : 0 < m) (h0m : F0.Monic) (h0d : F0.natDegree = m)
    (h2 : F2.degree < (m : WithBot ℕ)) (hcop0 : IsCoprime F0 (X * F2)) (hcop1 : IsCoprime (F0 + 1) (X * F2)) :
    ∃ R : F3Poly, ∀ F1 : F3Poly, F1.degree < (m : WithBot ℕ) →
      mobiusF3 (f3Combine F0 F1 F2) * mobiusF3 (f3Combine F0 F1 F2 + 1) = jacobiF3 (F1 - R) (A0 F0 F2 * A0 (F0 + 1) F2) := by
  have h01 := monic_add_lt h0m h0d (deg_one_lt hm)
  have hA0 := (A0_monic_deg h0m h0d h2).1.ne_zero; have hA1 := (A0_monic_deg h01.1 h01.2 h2).1.ne_zero
  obtain ⟨r0, hr0⟩ := jacobiF3_Fprime_div_A0_linearize hA0 dvd_rfl (isCoprime_F0_A0 hcop0)
  obtain ⟨r1, hr1⟩ := jacobiF3_Fprime_div_A0_linearize hA1 dvd_rfl (isCoprime_F0_A0 hcop1)
  obtain ⟨R, hR⟩ := crt_linearize_two hA0 hA1 ⟨-1, 1, by unfold A0; rw [poly_add_cube]; ring⟩ r0 r1
  exact ⟨R, fun F1 h1 => by rw [f3Combine_add_one, zero_sign_reciprocity_formA hm h0m h0d h1 h2 (deg_one_lt hm),
    jacobiF3_mul_right hA0 hA1, hr0 F1, hr1 F1, hR F1]⟩
/-- **2. 2-Point Quadratic Shift `(0, T^2)` CRT Degree-1 Linearization (`F1`-fiber, zero sign)**. -/
theorem crt_2pt_quad_f1 {F0 F2 : F3Poly} {m : ℕ} (hm : 0 < m) (h0m : F0.Monic) (h0d : F0.natDegree = m)
    (h2 : F2.degree < (m : WithBot ℕ)) (hcop0 : IsCoprime F0 (X * F2)) (hcopq : IsCoprime F0 (X * (F2 + 1)))
    (hcopA : IsCoprime (A0 F0 F2) (A0 F0 (F2 + 1))) :
    ∃ R : F3Poly, ∀ F1 : F3Poly, F1.degree < (m : WithBot ℕ) →
      mobiusF3 (f3Combine F0 F1 F2) * mobiusF3 (f3Combine F0 F1 F2 + X ^ 2) = jacobiF3 (F1 - R) (A0 F0 F2 * A0 F0 (F2 + 1)) := by
  have h2' := deg_add_one_lt hm h2
  have hA0 := (A0_monic_deg h0m h0d h2).1.ne_zero; have hAq := (A0_monic_deg h0m h0d h2').1.ne_zero
  obtain ⟨r0, hr0⟩ := jacobiF3_Fprime_div_A0_linearize hA0 dvd_rfl (isCoprime_F0_A0 hcop0)
  obtain ⟨rq, hrq⟩ := jacobiF3_Fprime_div_A0_linearize hAq dvd_rfl (isCoprime_F0_A0 hcopq)
  obtain ⟨R, hR⟩ := crt_linearize_two hA0 hAq hcopA r0 rq
  refine ⟨R, fun F1 h1 => ?_⟩
  rw [f3Combine_add_X2, mobiusF3_eq_eps3m_jacobiF3_A0 hm h0m h0d h1 h2, mobiusF3_eq_eps3m_jacobiF3_A0 hm h0m h0d h1 h2', hr0 F1, hrq F1, ← hR F1]
  linear_combination jacobiF3 (F1 - r0) (A0 F0 F2) * jacobiF3 (F1 - rq) (A0 F0 (F2 + 1)) * eps3m_sq m
/-- **3. Perfect-Cube Binary Goldbach `G = 2 T^{3m}` CRT Linearization (`F1`-fiber)**. -/
theorem crt_goldbach_cube_f1 {F0 F2 : F3Poly} {m : ℕ} (hm : 0 < m) (h0m : F0.Monic) (h0d : F0.natDegree = m)
    (h2 : F2.degree < (m : WithBot ℕ)) (hcop0 : IsCoprime F0 (X * F2))
    (hcopG : IsCoprime (2 * X ^ m - F0) (X * F2)) (hcopA : IsCoprime (A0 F0 F2) (A0 (2 * X ^ m - F0) (-F2))) :
    ∃ R : F3Poly, ∀ F1 : F3Poly, F1.degree < (m : WithBot ℕ) →
      mobiusF3 (f3Combine F0 F1 F2) * mobiusF3 (2 * X ^ (3 * m) - f3Combine F0 F1 F2) =
        (-1 : ℤ) ^ m * jacobiF3 (F1 - R) (A0 F0 F2 * A0 (2 * X ^ m - F0) (-F2)) := by
  set H0 := 2 * X ^ m - F0; have hH0 := monic_two_X_pow_sub h0m h0d; have h2neg : (-F2).degree < (m : WithBot ℕ) := by rwa [degree_neg]
  have hA0 := A0_monic_deg h0m h0d h2; have hAG := A0_monic_deg hH0.1 hH0.2 h2neg
  obtain ⟨r0, hr0⟩ := jacobiF3_Fprime_div_A0_linearize hA0.1.ne_zero dvd_rfl (isCoprime_F0_A0 hcop0)
  obtain ⟨rG, hrG⟩ := jacobiF3_Fprime_div_A0_linearize hAG.1.ne_zero dvd_rfl (isCoprime_F0_A0 (by rw [mul_neg]; exact hcopG.neg_right))
  obtain ⟨R, hR⟩ := crt_linearize_two hA0.1.ne_zero hAG.1.ne_zero hcopA r0 (-rG)
  refine ⟨R, fun F1 h1 => ?_⟩
  have hshift : 2 * X ^ (3 * m) - f3Combine F0 F1 F2 = f3Combine H0 (-F1) (-F2) := by
    unfold f3Combine H0; rw [poly_sub_cube, mul_pow, show (2 : F3Poly) ^ 3 = 2 by rw [poly_two_eq_neg_one]; ring, ← pow_mul, mul_comm m 3]; ring
  rw [hshift, mobiusF3_eq_eps3m_jacobiF3_A0 hm h0m h0d h1 h2, mobiusF3_eq_eps3m_jacobiF3_A0 hm hH0.1 hH0.2 (by rwa [degree_neg]) h2neg,
    hr0 F1, hrG (-F1), show -F1 - rG = -(F1 - -rG) by ring, jacobiF3_neg_left, hAG.2,
    show (-1 : ℤ) ^ (3 * m) = (-1 : ℤ) ^ m by rw [show 3 * m = m + 2 * m by ring, pow_add, pow_mul]; norm_num, ← hR F1]
  linear_combination (-1 : ℤ) ^ m * jacobiF3 (F1 - r0) (A0 F0 F2) * jacobiF3 (F1 - -rG) (A0 H0 (-F2)) * eps3m_sq m
/-- **4. 2-Point Linear Shift `(0, T)` CRT Degree-1 Linearization (`F2`-fiber)**. -/
theorem crt_2pt_linear_f2 {F0 F1 : F3Poly} {m : ℕ} (hm : 0 < m) (h0m : F0.Monic) (h0d : F0.natDegree = m)
    (h1 : F1.degree < (m : WithBot ℕ)) (hcop0 : IsCoprime F0 (X * F1)) (hcopT : IsCoprime F0 (X * (F1 + 1)))
    (hcopB : IsCoprime (B0 F0 F1) (B0 F0 (F1 + 1))) :
    ∃ R : F3Poly, ∀ F2 : F3Poly, F2.degree < (m : WithBot ℕ) →
      mobiusF3 (f3Combine F0 F1 F2) * mobiusF3 (f3Combine F0 F1 F2 + X) =
        jacobiF3 (-F0 * F1) (B0 F0 F1) * jacobiF3 (-F0 * (F1 + 1)) (B0 F0 (F1 + 1)) * jacobiF3 (F2 - R) (B0 F0 F1 * B0 F0 (F1 + 1)) := by
  simpa only [f3Combine_add_X] using crt_2pt_f2_aux hm h0m h0d h1 h0m h0d (deg_add_one_lt hm h1) hcop0 hcopT hcopB
/-- **5. 2-Point Mixed Shift `(0, 1 + T)` CRT Degree-1 Linearization (`F2`-fiber)**. -/
theorem crt_2pt_mixed_1T_f2 {F0 F1 : F3Poly} {m : ℕ} (hm : 0 < m) (h0m : F0.Monic) (h0d : F0.natDegree = m)
    (h1 : F1.degree < (m : WithBot ℕ)) (hcop0 : IsCoprime F0 (X * F1)) (hcop1 : IsCoprime (F0 + 1) (X * (F1 + 1)))
    (hcopB : IsCoprime (B0 F0 F1) (B0 (F0 + 1) (F1 + 1))) :
    ∃ R : F3Poly, ∀ F2 : F3Poly, F2.degree < (m : WithBot ℕ) →
      mobiusF3 (f3Combine F0 F1 F2) * mobiusF3 (f3Combine F0 F1 F2 + 1 + X) =
        jacobiF3 (-F0 * F1) (B0 F0 F1) * jacobiF3 (-(F0 + 1) * (F1 + 1)) (B0 (F0 + 1) (F1 + 1)) *
          jacobiF3 (F2 - R) (B0 F0 F1 * B0 (F0 + 1) (F1 + 1)) := by
  have h0' := monic_add_lt h0m h0d (deg_one_lt hm)
  simpa only [f3Combine_add_one, f3Combine_add_X] using crt_2pt_f2_aux hm h0m h0d h1 h0'.1 h0'.2 (deg_add_one_lt hm h1) hcop0 hcop1 hcopB
/-- **6. 2-Point Mixed Shift `(0, 1 + T)` CRT Degree-1 Linearization (`F0`-fiber)**. -/
theorem crt_2pt_mixed_1T_f0 {F1 F2 : F3Poly} {m : ℕ} (hm : 0 < m) (h1 : F1.degree < (m : WithBot ℕ))
    (h2 : F2.degree < (m : WithBot ℕ)) (hcop1 : IsCoprime F1 F2) (hcop2 : IsCoprime (F1 + 1) F2)
    (hFp0 : Fprime F1 F2 ≠ 0) (hFp1 : Fprime (F1 + 1) F2 ≠ 0) :
    ∃ R : F3Poly, ∀ F0 : F3Poly, F0.Monic → F0.natDegree = m →
      mobiusF3 (f3Combine F0 F1 F2) * mobiusF3 (f3Combine F0 F1 F2 + 1 + X) =
        epsSign (Fprime F1 F2) (3 * m) * epsSign (Fprime (F1 + 1) F2) (3 * m) * jacobiF3 (F0 - R) (Fprime F1 F2 * Fprime (F1 + 1) F2) := by
  obtain ⟨Γ1, hΓ1⟩ := jacobiF3_A0_Fprime_linearize hcop1 hFp0; obtain ⟨Γ2, hΓ2⟩ := jacobiF3_A0_Fprime_linearize hcop2 hFp1
  obtain ⟨R, hR⟩ := crt_linearize_two hFp0 hFp1 ⟨-1, 1, by unfold Fprime; rw [poly_add_cube]; ring⟩ Γ1 (Γ2 - 1)
  refine ⟨R, fun F0 h0m h0d => ?_⟩
  have h0' := monic_add_lt h0m h0d (deg_one_lt hm); have hF0 := f3Combine_monic_deg h0m h0d h1 h2
  have hF1 := f3Combine_monic_deg h0'.1 h0'.2 (deg_add_one_lt hm h1) h2
  rw [f3Combine_add_one, f3Combine_add_X, unfactored_legendrification_A0 hF0.1 hFp0, hF0.2,
    unfactored_legendrification_A0 hF1.1 hFp1, hF1.2, hΓ1 F0, hΓ2 (F0 + 1), show F0 + 1 - Γ2 = F0 - (Γ2 - 1) by ring, ← hR F0]; ring
/-- **7. 2-Point Mixed Shift `(0, T^2 + T)` CRT Degree-1 Linearization (`F0`-fiber)**. -/
theorem crt_2pt_mixed_T2T_f0 {F1 F2 : F3Poly} {m : ℕ} (hm : 0 < m) (h1 : F1.degree < (m : WithBot ℕ))
    (h2 : F2.degree < (m : WithBot ℕ)) (hcop1 : IsCoprime F1 F2) (hcop2 : IsCoprime (F1 + 1) (F2 + 1))
    (hFp0 : Fprime F1 F2 ≠ 0) (hFp1 : Fprime (F1 + 1) (F2 + 1) ≠ 0) (hcopF : IsCoprime (Fprime F1 F2) (Fprime (F1 + 1) (F2 + 1))) :
    ∃ R : F3Poly, ∀ F0 : F3Poly, F0.Monic → F0.natDegree = m →
      mobiusF3 (f3Combine F0 F1 F2) * mobiusF3 (f3Combine F0 F1 F2 + X ^ 2 + X) =
        epsSign (Fprime F1 F2) (3 * m) * epsSign (Fprime (F1 + 1) (F2 + 1)) (3 * m) *
          jacobiF3 (F0 - R) (Fprime F1 F2 * Fprime (F1 + 1) (F2 + 1)) := by
  obtain ⟨Γ1, hΓ1⟩ := jacobiF3_A0_Fprime_linearize hcop1 hFp0; obtain ⟨Γ2, hΓ2⟩ := jacobiF3_A0_Fprime_linearize hcop2 hFp1
  obtain ⟨R, hR⟩ := crt_linearize_two hFp0 hFp1 hcopF Γ1 Γ2
  refine ⟨R, fun F0 h0m h0d => ?_⟩
  have hF0 := f3Combine_monic_deg h0m h0d h1 h2; have hF1 := f3Combine_monic_deg h0m h0d (deg_add_one_lt hm h1) (deg_add_one_lt hm h2)
  rw [f3Combine_add_X2, f3Combine_add_X, unfactored_legendrification_A0 hF0.1 hFp0, hF0.2,
    unfactored_legendrification_A0 hF1.1 hFp1, hF1.2, hΓ1 F0, hΓ2 F0, ← hR F0]; ring
/-- **8. Non-Cube Binary Goldbach `G = 2 T^{3m} + T` CRT Degree-1 Linearization (`F0`-fiber)**. -/
theorem crt_goldbach_noncube_f0 {F1 F2 : F3Poly} {m : ℕ} (hm : 0 < m) (h1 : F1.degree < (m : WithBot ℕ))
    (h2 : F2.degree < (m : WithBot ℕ)) (hcop1 : IsCoprime F1 F2) (hcop2 : IsCoprime (1 - F1) (-F2))
    (hFp0 : Fprime F1 F2 ≠ 0) (hFp1 : Fprime (1 - F1) (-F2) ≠ 0) :
    ∃ R : F3Poly, ∀ F0 : F3Poly, F0.Monic → F0.natDegree = m →
      mobiusF3 (f3Combine F0 F1 F2) * mobiusF3 (2 * X ^ (3 * m) + X - f3Combine F0 F1 F2) =
        (-1 : ℤ) ^ (Fprime (1 - F1) (-F2)).natDegree * epsSign (Fprime F1 F2) (3 * m) *
          epsSign (Fprime (1 - F1) (-F2)) (3 * m) * jacobiF3 (F0 - R) (Fprime F1 F2 * Fprime (1 - F1) (-F2)) := by
  have h1' : (1 - F1).degree < (m : WithBot ℕ) := lt_of_le_of_lt (degree_sub_le _ _) (max_lt (deg_one_lt hm) h1)
  have h2' : (-F2).degree < (m : WithBot ℕ) := by rwa [degree_neg]
  obtain ⟨Γ1, hΓ1⟩ := jacobiF3_A0_Fprime_linearize hcop1 hFp0; obtain ⟨Γ2, hΓ2⟩ := jacobiF3_A0_Fprime_linearize hcop2 hFp1
  obtain ⟨R, hR⟩ := crt_linearize_two hFp0 hFp1 ⟨1, 1, by unfold Fprime; rw [poly_sub_cube]; ring⟩ Γ1 (2 * X ^ m - Γ2)
  refine ⟨R, fun F0 h0m h0d => ?_⟩
  set H0 := 2 * X ^ m - F0; have hH0 := monic_two_X_pow_sub h0m h0d
  have hF0 := f3Combine_monic_deg h0m h0d h1 h2; have hFG := f3Combine_monic_deg hH0.1 hH0.2 h1' h2'
  have hshift : 2 * X ^ (3 * m) + X - f3Combine F0 F1 F2 = f3Combine H0 (1 - F1) (-F2) := by
    unfold f3Combine H0; rw [poly_sub_cube, poly_sub_cube, mul_pow,
      show (2 : F3Poly) ^ 3 = 2 by rw [poly_two_eq_neg_one]; ring, ← pow_mul, mul_comm m 3]; ring
  rw [hshift, unfactored_legendrification_A0 hF0.1 hFp0, hF0.2, unfactored_legendrification_A0 hFG.1 hFp1, hFG.2,
    hΓ1 F0, hΓ2 H0, show H0 - Γ2 = -(F0 - (2 * X ^ m - Γ2)) by unfold H0; ring, jacobiF3_neg_left, ← hR F0]; ring
/-- **9. 3-Point Supersingular Elliptic `(0, 1, 2)` CRT Degree-1 Linearization (`F1`-fiber, `T^2`-reduced)**. -/
theorem crt_3pt_elliptic_f1 {F0 F2 A0_red : F3Poly} {m : ℕ} (hm : 0 < m) (h0m : F0.Monic) (h0d : F0.natDegree = m)
    (h2 : F2.degree < (m : WithBot ℕ)) (hred : A0 F0 F2 = X ^ 2 * A0_red) (hcop_red : IsCoprime F0 A0_red)
    (hcop1 : IsCoprime (F0 + 1) (X * F2)) (hcop2 : IsCoprime (F0 + 2) (X * F2)) :
    ∃ R : F3Poly, ∀ F1 : F3Poly, F1.degree < (m : WithBot ℕ) →
      mobiusF3 (f3Combine F0 F1 F2) * mobiusF3 (f3Combine F0 F1 F2 + 1) * mobiusF3 (f3Combine F0 F1 F2 + 2) =
        eps3m m * (if X ∣ F1 then 0 else 1) * jacobiF3 (F1 - R) (A0_red * A0 (F0 + 1) F2 * A0 (F0 + 2) F2) := by
  have h01 := monic_add_lt h0m h0d (deg_one_lt hm)
  have h02 := monic_add_lt h0m h0d (by rw [poly_two_eq_neg_one, degree_neg]; exact deg_one_lt hm : (2 : F3Poly).degree < (m : WithBot ℕ))
  have hA0 := (A0_monic_deg h0m h0d h2).1.ne_zero; have hA0r : A0_red ≠ 0 := fun h => by rw [h, mul_zero] at hred; exact hA0 hred
  have hA1 := (A0_monic_deg h01.1 h01.2 h2).1.ne_zero; have hA2 := (A0_monic_deg h02.1 h02.2 h2).1.ne_zero
  have hcop01 : IsCoprime A0_red (A0 (F0 + 1) F2) := ⟨-(X ^ 2), 1, by
    have : A0 (F0 + 1) F2 - A0 F0 F2 = 1 := by unfold A0; rw [poly_add_cube]; ring
    rw [hred] at this; linear_combination this⟩
  have hcop02 : IsCoprime A0_red (A0 (F0 + 2) F2) := ⟨X ^ 2, -1, by
    have : A0 (F0 + 2) F2 - A0 F0 F2 = -1 := by unfold A0; rw [poly_add_cube, poly_two_eq_neg_one]; ring
    rw [hred] at this; linear_combination -this⟩
  have hcop12 : IsCoprime (A0 (F0 + 1) F2) (A0 (F0 + 2) F2) := ⟨-1, 1, by
    unfold A0; rw [poly_add_cube, poly_add_cube, poly_two_eq_neg_one]
    rw [show -1 * (F0 ^ 3 + 1 ^ 3 - X ^ 2 * F2 ^ 3) + 1 * (F0 ^ 3 + (-1) ^ 3 - X ^ 2 * F2 ^ 3) = -2 by ring, poly_two_eq_neg_one, neg_neg]⟩
  obtain ⟨r0, hr0⟩ := jacobiF3_Fprime_div_A0_linearize hA0r ⟨X ^ 2, by rw [hred]; ring⟩ hcop_red
  obtain ⟨r1, hr1⟩ := jacobiF3_Fprime_div_A0_linearize hA1 dvd_rfl (isCoprime_F0_A0 hcop1)
  obtain ⟨r2, hr2⟩ := jacobiF3_Fprime_div_A0_linearize hA2 dvd_rfl (isCoprime_F0_A0 hcop2)
  obtain ⟨R, hR⟩ := crt_linearize_three hA0r hA1 hA2 hcop01 hcop02 hcop12 r0 r1 r2
  refine ⟨R, fun F1 h1 => ?_⟩
  have hX2 : jacobiF3 (Fprime F1 F2) (X ^ 2) = if X ∣ F1 then 0 else 1 := by
    rw [sq, jacobiF3_mul_right X_ne_zero X_ne_zero, jacobiF3_congr (A2 := F1 ^ 3) ⟨-(F2 ^ 3), by unfold Fprime; ring⟩, jacobiF3_cube]
    split_ifs with hX
    · rw [← jacobiF3_mod F1 X, EuclideanDomain.mod_eq_zero.mpr hX, jacobiF3_zero_left (by simp), mul_zero]
    · exact jacobiF3_sq_self (isCoprime_of_no_common_irreducible fun p hp hp1 hpX => hX (dvd_trans (hp.associated_of_dvd irreducible_X hpX).symm.dvd hp1)) X_ne_zero
  rw [f3Combine_add_one, show f3Combine F0 F1 F2 + 2 = f3Combine (F0 + 2) F1 F2 by unfold f3Combine; rw [poly_add_cube, poly_two_eq_neg_one]; ring,
    mobiusF3_eq_eps3m_jacobiF3_A0 hm h0m h0d h1 h2, mobiusF3_eq_eps3m_jacobiF3_A0 hm h01.1 h01.2 h1 h2,
    mobiusF3_eq_eps3m_jacobiF3_A0 hm h02.1 h02.2 h1 h2, hred, jacobiF3_mul_right (pow_ne_zero 2 X_ne_zero) hA0r, hX2, hr0 F1, hr1 F1, hr2 F1, ← hR F1]
  linear_combination eps3m m * (if X ∣ F1 then 0 else 1) * jacobiF3 (F1 - r0) A0_red *
    jacobiF3 (F1 - r1) (A0 (F0 + 1) F2) * jacobiF3 (F1 - r2) (A0 (F0 + 2) F2) * eps3m_sq m
/-- **10. 3-Point Mixed Shift `(0, 1, T)` CRT Degree-1 Linearization (`F2`-fiber)**. -/
theorem crt_3pt_mixed_01T_f2 {F0 F1 : F3Poly} {m : ℕ} (hm : 0 < m) (h0m : F0.Monic) (h0d : F0.natDegree = m)
    (h1 : F1.degree < (m : WithBot ℕ)) (hcop0 : IsCoprime F0 (X * F1)) (hcop1 : IsCoprime (F0 + 1) (X * F1))
    (hcopT : IsCoprime F0 (X * (F1 + 1))) (hB0T : IsCoprime (B0 F0 F1) (B0 F0 (F1 + 1))) (hB1T : IsCoprime (B0 (F0 + 1) F1) (B0 F0 (F1 + 1))) :
    ∃ R : F3Poly, ∀ F2 : F3Poly, F2.degree < (m : WithBot ℕ) →
      mobiusF3 (f3Combine F0 F1 F2) * mobiusF3 (f3Combine F0 F1 F2 + 1) * mobiusF3 (f3Combine F0 F1 F2 + X) =
        eps3m m * jacobiF3 (-F0 * F1) (B0 F0 F1) * jacobiF3 (-(F0 + 1) * F1) (B0 (F0 + 1) F1) *
          jacobiF3 (-F0 * (F1 + 1)) (B0 F0 (F1 + 1)) * jacobiF3 (F2 - R) (B0 F0 F1 * B0 (F0 + 1) F1 * B0 F0 (F1 + 1)) := by
  have h01 := monic_add_lt h0m h0d (deg_one_lt hm); have h1' := deg_add_one_lt hm h1
  have hB0 := (B0_monic_deg h0m h0d h1).1.ne_zero; have hB1 := (B0_monic_deg h01.1 h01.2 h1).1.ne_zero; have hBT := (B0_monic_deg h0m h0d h1').1.ne_zero
  obtain ⟨s0, hs0⟩ := jacobiF3_Fprime_B0_linearize hB0 (isCoprime_F0_F1_B0 hcop0).1 (isCoprime_F0_F1_B0 hcop0).2
  obtain ⟨s1, hs1⟩ := jacobiF3_Fprime_B0_linearize hB1 (isCoprime_F0_F1_B0 hcop1).1 (isCoprime_F0_F1_B0 hcop1).2
  obtain ⟨sT, hsT⟩ := jacobiF3_Fprime_B0_linearize hBT (isCoprime_F0_F1_B0 hcopT).1 (isCoprime_F0_F1_B0 hcopT).2
  obtain ⟨R, hR⟩ := crt_linearize_three hB0 hB1 hBT ⟨-1, 1, by unfold B0; rw [poly_add_cube]; ring⟩ hB0T hB1T s0 s1 sT
  refine ⟨R, fun F2 h2 => ?_⟩
  rw [f3Combine_add_one, f3Combine_add_X, mobiusF3_eq_eps3m_jacobiF3_B0 hm h0m h0d h1 h2,
    mobiusF3_eq_eps3m_jacobiF3_B0 hm h01.1 h01.2 h1 h2, mobiusF3_eq_eps3m_jacobiF3_B0 hm h0m h0d h1' h2, hs0 F2, hs1 F2, hsT F2, ← hR F2]
  linear_combination eps3m m * jacobiF3 (-F0 * F1) (B0 F0 F1) * jacobiF3 (-(F0 + 1) * F1) (B0 (F0 + 1) F1) *
    jacobiF3 (-F0 * (F1 + 1)) (B0 F0 (F1 + 1)) * jacobiF3 (F2 - s0) (B0 F0 F1) *
    jacobiF3 (F2 - s1) (B0 (F0 + 1) F1) * jacobiF3 (F2 - sT) (B0 F0 (F1 + 1)) * eps3m_sq m
/-- **11. 3-Point Mixed Shift `(0, T, T^2)` CRT Degree-1 Linearization (`F0`-fiber)**. -/
theorem crt_3pt_mixed_0TT2_f0 {F1 F2 : F3Poly} {m : ℕ} (hm : 0 < m)
    (h1 : F1.degree < (m : WithBot ℕ)) (h2 : F2.degree < (m : WithBot ℕ))
    (hcop0 : IsCoprime F1 F2) (hcopT : IsCoprime (F1 + 1) F2) (hcopQ : IsCoprime F1 (F2 + 1))
    (hFp0 : Fprime F1 F2 ≠ 0) (hFpT : Fprime (F1 + 1) F2 ≠ 0) (hFpQ : Fprime F1 (F2 + 1) ≠ 0)
    (h0Q : IsCoprime (Fprime F1 F2) (Fprime F1 (F2 + 1))) (hTQ : IsCoprime (Fprime (F1 + 1) F2) (Fprime F1 (F2 + 1))) :
    ∃ R : F3Poly, ∀ F0 : F3Poly, F0.Monic → F0.natDegree = m →
      mobiusF3 (f3Combine F0 F1 F2) * mobiusF3 (f3Combine F0 F1 F2 + X) * mobiusF3 (f3Combine F0 F1 F2 + X ^ 2) =
        epsSign (Fprime F1 F2) (3 * m) * epsSign (Fprime (F1 + 1) F2) (3 * m) * epsSign (Fprime F1 (F2 + 1)) (3 * m) *
          jacobiF3 (F0 - R) (Fprime F1 F2 * Fprime (F1 + 1) F2 * Fprime F1 (F2 + 1)) := by
  obtain ⟨Γ0, hΓ0⟩ := jacobiF3_A0_Fprime_linearize hcop0 hFp0; obtain ⟨ΓT, hΓT⟩ := jacobiF3_A0_Fprime_linearize hcopT hFpT
  obtain ⟨ΓQ, hΓQ⟩ := jacobiF3_A0_Fprime_linearize hcopQ hFpQ
  obtain ⟨R, hR⟩ := crt_linearize_three hFp0 hFpT hFpQ ⟨-1, 1, by unfold Fprime; rw [poly_add_cube]; ring⟩ h0Q hTQ Γ0 ΓT ΓQ
  refine ⟨R, fun F0 h0m h0d => ?_⟩
  have hF0 := f3Combine_monic_deg h0m h0d h1 h2; have hFT := f3Combine_monic_deg h0m h0d (deg_add_one_lt hm h1) h2
  have hFQ := f3Combine_monic_deg h0m h0d h1 (deg_add_one_lt hm h2)
  rw [f3Combine_add_X, f3Combine_add_X2, unfactored_legendrification_A0 hF0.1 hFp0, hF0.2,
    unfactored_legendrification_A0 hFT.1 hFpT, hFT.2, unfactored_legendrification_A0 hFQ.1 hFpQ, hFQ.2, hΓ0 F0, hΓT F0, hΓQ F0, ← hR F0]; ring

end FrobeniusTrinityCRT
end

end Char3Chowla
