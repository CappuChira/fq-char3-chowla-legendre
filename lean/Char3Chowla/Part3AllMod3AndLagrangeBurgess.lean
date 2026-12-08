import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Repo D Sprint 3: All-Mod-3 `F_3[T]` Completion, 5-Line Lagrange Composite Moment `W_{2r}`,
Zero-Log-Loss Energy, & Exact Reciprocal Twin-Goldbach Bijection
Standalone pure-Mathlib Lean 4.36 formalization of Wave 112-C Tracks 1, 2 (Theorem 2.2),
and 3 (Theorem 3.1):
1. All-Mod-3 `F_3[T]` zero-drop & structural completion (`M_{3m}, M_{3m+1}, M_{3m+2}`),
   universal `F_0`-fiber Goldbach non-vanishing derivative (`3 ∤ n`), and `T^1`-only reduction.
2. 5-Line Lagrange-interpolation matching-subspace bound `finrank Λ ≤ max (r*m) (2*r*m - r*δ)`,
   exact `ZMod 3` splitting-field base change & cardinality bound, zero-log-loss shifted-interval
   Burgess energy `E ≤ 2 * |A| * H`, and explicit `W_4 / W_6 / W_8` & `3^{-n/144}` arithmetic.
3. Exact reciprocal polynomial involution `polyRev`, `goldbachCount_2Xn n = 2 * twinCount n`
   for all `n ≥ 2`, and 3-point `(0, 1, 2)` prime-triple vanishing with Frobenius witness.
-/

open scoped BigOperators Polynomial Classical
open Polynomial

namespace Char3Chowla.AllMod3Lagrange
noncomputable section
/-- Shorthand for the polynomial ring `F_3[T]`. -/
abbrev F3Poly := Polynomial (ZMod 3)

/-! ## Section 1: All-Mod-3 `F_3[T]` Zero-Drop & Structural Completion -/
section AllMod3Completion
lemma zmod3_cases (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  fin_cases a <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
lemma zmod3_cube (a : ZMod 3) : a ^ 3 = a := by
  rcases zmod3_cases a with rfl | rfl | rfl <;> decide
lemma poly_C_three : C (3 : ZMod 3) = (0 : F3Poly) := by
  rw [show (3 : ZMod 3) = 0 by decide, map_zero]
lemma poly_C_two : C (2 : ZMod 3) = (-1 : F3Poly) := by
  rw [show (2 : ZMod 3) = -1 by decide, map_neg, map_one]
lemma poly_three_eq_zero : (3 : F3Poly) = 0 := by rw [← Polynomial.C_ofNat, poly_C_three]
lemma poly_two_eq_neg_one : (2 : F3Poly) = -1 := by rw [← Polynomial.C_ofNat, poly_C_two]
lemma poly_add_cube (f g : F3Poly) : (f + g) ^ 3 = f ^ 3 + g ^ 3 := by
  rw [show (f + g) ^ 3 = f ^ 3 + g ^ 3 + 3 * (f ^ 2 * g + f * g ^ 2) by ring,
    poly_three_eq_zero, zero_mul, add_zero]
lemma poly_sum_cube {ι : Type*} (s : Finset ι) (f : ι → F3Poly) : (∑ i ∈ s, f i) ^ 3 = ∑ i ∈ s, (f i) ^ 3 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, poly_add_cube, ih, Finset.sum_insert ha]
lemma coeff_finset_sum {K : Type*} [Field K] {ι : Type*} (s : Finset ι) (f : ι → K[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  rw [← Polynomial.lcoeff_apply, map_sum]; rfl
lemma coeff_cube (f : F3Poly) (k : ℕ) : (f ^ 3).coeff k = if 3 ∣ k then f.coeff (k / 3) else 0 := by
  conv_lhs => rw [f.as_sum_range, poly_sum_cube]
  simp_rw [show ∀ i : ℕ, (monomial i (f.coeff i)) ^ 3 = monomial (3 * i) (f.coeff i) from
    fun i => by rw [monomial_pow, zmod3_cube, mul_comm]]
  rw [coeff_finset_sum]; simp_rw [Polynomial.coeff_monomial]; split_ifs with h3
  · rcases h3 with ⟨m, rfl⟩
    rw [Nat.mul_div_cancel_left m (by norm_num : 0 < 3)]
    by_cases hm : m < f.natDegree + 1
    · rw [Finset.sum_eq_single m (fun b _ hbm => by simp [show 3 * b ≠ 3 * m by omega])
        (fun h => absurd (Finset.mem_range.mpr hm) h)]; simp
    · rw [Finset.sum_eq_zero fun b hb => by
        have := Finset.mem_range.mp hb; simp [show 3 * b ≠ 3 * m by omega],
        coeff_eq_zero_of_natDegree_lt (by omega)]
  · exact Finset.sum_eq_zero fun b _ => by simp [show 3 * b ≠ k from fun h => h3 ⟨b, h.symm⟩]
lemma coeff_X_pow_mul_cube (f : F3Poly) (r n : ℕ) :
    (X ^ r * f ^ 3).coeff n = if r ≤ n ∧ 3 ∣ (n - r) then f.coeff ((n - r) / 3) else 0 := by
  rw [coeff_X_pow_mul']; split_ifs with h1 h2 h2
  · rw [coeff_cube]; simp [h2.2]
  · rw [coeff_cube]; simp [show ¬(3 ∣ (n - r)) from fun h => h2 ⟨h1, h⟩]
  · exact absurd h2.1 h1
  · rfl
lemma deriv_cube (f : F3Poly) : derivative (f ^ 3) = 0 := by
  rw [derivative_pow, show C ((3 : ℕ) : ZMod 3) = (0 : F3Poly) by simpa using poly_C_three,
    zero_mul, zero_mul]
/-- Frobenius-3 polynomial recombination `F0^3 + T F1^3 + T^2 F2^3`. -/
def f3Combine (F0 F1 F2 : F3Poly) : F3Poly := F0 ^ 3 + X * F1 ^ 3 + X ^ 2 * F2 ^ 3
/-- Characteristic-3 derivative `F'(F1, F2) = F1^3 - T F2^3`. -/
def Fprime (F1 F2 : F3Poly) : F3Poly := F1 ^ 3 - X * F2 ^ 3
/-- Companion polynomial `A_0(F0, F2) = F0^3 - T^2 F2^3`. -/
def A0 (F0 F2 : F3Poly) : F3Poly := F0 ^ 3 - X ^ 2 * F2 ^ 3
/-- Companion polynomial `B_0(F0, F1) = F0^3 - T F1^3`. -/
def B0 (F0 F1 : F3Poly) : F3Poly := F0 ^ 3 - X * F1 ^ 3
lemma coeff_f3Combine (F0 F1 F2 : F3Poly) (n : ℕ) : (f3Combine F0 F1 F2).coeff n = if n % 3 = 0 then F0.coeff (n / 3)
      else if n % 3 = 1 then F1.coeff (n / 3) else F2.coeff (n / 3) := by
  unfold f3Combine
  rw [coeff_add, coeff_add, coeff_cube, show X * F1 ^ 3 = X ^ 1 * F1 ^ 3 by simp,
    coeff_X_pow_mul_cube, coeff_X_pow_mul_cube]
  rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h | h | h
  · simp [h, Nat.dvd_of_mod_eq_zero h, show ¬(1 ≤ n ∧ 3 ∣ (n - 1)) by omega,
      show ¬(2 ≤ n ∧ 3 ∣ (n - 2)) by omega]
  · simp [h, show ¬(3 ∣ n) by omega, show 1 ≤ n ∧ 3 ∣ (n - 1) by omega,
      show ¬(2 ≤ n ∧ 3 ∣ (n - 2)) by omega, show (n - 1) / 3 = n / 3 by omega]
  · simp [h, show ¬(3 ∣ n) by omega, show ¬(1 ≤ n ∧ 3 ∣ (n - 1)) by omega,
      show 2 ≤ n ∧ 3 ∣ (n - 2) by omega, show (n - 2) / 3 = n / 3 by omega]
lemma deriv_f3Combine (F0 F1 F2 : F3Poly) : derivative (f3Combine F0 F1 F2) = Fprime F1 F2 := by
  unfold f3Combine Fprime
  rw [derivative_add, derivative_add, deriv_cube, zero_add, derivative_mul, derivative_X,
    one_mul, deriv_cube, mul_zero, add_zero, derivative_mul, derivative_pow, derivative_X,
    mul_one, deriv_cube, mul_zero, add_zero]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; rw [poly_C_two]; ring
lemma f3Combine_sub_A0 (F0 F1 F2 : F3Poly) : f3Combine F0 F1 F2 - A0 F0 F2 = X * Fprime F1 F2 := by
  unfold f3Combine A0 Fprime
  rw [show F0 ^ 3 + X * F1 ^ 3 + X ^ 2 * F2 ^ 3 - (F0 ^ 3 - X ^ 2 * F2 ^ 3) =
      X * F1 ^ 3 + 2 * X ^ 2 * F2 ^ 3 by ring, poly_two_eq_neg_one]; ring
lemma f3Combine_sub_B0 (F0 F1 F2 : F3Poly) : f3Combine F0 F1 F2 - B0 F0 F1 = -(X * Fprime F1 F2) := by
  unfold f3Combine B0 Fprime
  rw [show F0 ^ 3 + X * F1 ^ 3 + X ^ 2 * F2 ^ 3 - (F0 ^ 3 - X * F1 ^ 3) =
      2 * X * F1 ^ 3 + X ^ 2 * F2 ^ 3 by ring, poly_two_eq_neg_one]; ring
lemma monic_and_natDegree_of_coeff {p : F3Poly} {d : ℕ} (hd : p.coeff d = 1) (hgt : ∀ k, d < k → p.coeff k = 0) :
    p.Monic ∧ p.natDegree = d := by
  have hdeg : p.natDegree = d :=
    le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr hgt)
      (le_natDegree_of_ne_zero (by rw [hd]; decide))
  exact ⟨by rw [Monic, leadingCoeff, hdeg, hd], hdeg⟩
lemma coeff_eq_zero_of_degree_lt {f : F3Poly} {m k : ℕ} (hf : f.degree < (m : WithBot ℕ)) (hk : m ≤ k) : f.coeff k = 0 :=
  Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hf (WithBot.coe_le_coe.mpr hk))
lemma coeff_eq_zero_of_natDegree_le {f : F3Poly} {m k : ℕ} (hf : f.natDegree ≤ m) (hk : m < k) : f.coeff k = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf hk)
/-- Class `n = 3m`: `f3Combine` is monic of exact degree `3m`. -/
theorem f3Combine_monic_deg_3m0 {m : ℕ} {F0 F1 F2 : F3Poly} (h0m : F0.Monic) (h0d : F0.natDegree = m)
    (h1 : F1.degree < (m : WithBot ℕ)) (h2 : F2.degree < (m : WithBot ℕ)) :
    (f3Combine F0 F1 F2).Monic ∧ (f3Combine F0 F1 F2).natDegree = 3 * m := by
  apply monic_and_natDegree_of_coeff
  · rw [coeff_f3Combine, show (3 * m) % 3 = 0 by omega, show (3 * m) / 3 = m by omega]
    simp only [↓reduceIte]; rw [← h0d, h0m.coeff_natDegree]
  · intro k hk; rw [coeff_f3Combine]; split_ifs with hmod0 hmod1
    · exact coeff_eq_zero_of_natDegree_le h0d.le (by omega)
    · exact coeff_eq_zero_of_degree_lt h1 (by omega)
    · exact coeff_eq_zero_of_degree_lt h2 (by omega)
/-- Class `n = 3m + 1`: `f3Combine` is monic of exact degree `3m + 1`. -/
theorem f3Combine_monic_deg_3m1 {m : ℕ} {F0 F1 F2 : F3Poly} (h1m : F1.Monic) (h1d : F1.natDegree = m)
    (h0 : F0.natDegree ≤ m) (h2 : F2.degree < (m : WithBot ℕ)) :
    (f3Combine F0 F1 F2).Monic ∧ (f3Combine F0 F1 F2).natDegree = 3 * m + 1 := by
  apply monic_and_natDegree_of_coeff
  · rw [coeff_f3Combine, show (3 * m + 1) % 3 = 1 by omega, show (3 * m + 1) / 3 = m by omega]
    simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; rw [← h1d, h1m.coeff_natDegree]
  · intro k hk; rw [coeff_f3Combine]; split_ifs with hmod0 hmod1
    · exact coeff_eq_zero_of_natDegree_le h0 (by omega)
    · exact coeff_eq_zero_of_natDegree_le h1d.le (by omega)
    · exact coeff_eq_zero_of_degree_lt h2 (by omega)
/-- Class `n = 3m + 1`: `Fprime` is automatically monic of exact degree `3m` (zero drop). -/
theorem Fprime_monic_deg_3m1 {m : ℕ} {F1 F2 : F3Poly}
    (h1m : F1.Monic) (h1d : F1.natDegree = m) (h2 : F2.degree < (m : WithBot ℕ)) :
    (Fprime F1 F2).Monic ∧ (Fprime F1 F2).natDegree = 3 * m := by
  apply monic_and_natDegree_of_coeff
  · unfold Fprime
    rw [coeff_sub, coeff_cube, show X * F2 ^ 3 = X ^ 1 * F2 ^ 3 by simp, coeff_X_pow_mul_cube]
    split_ifs <;> try omega
    rw [show (3 * m) / 3 = m by omega, ← h1d, h1m.coeff_natDegree, sub_zero]
  · intro k hk; unfold Fprime
    rw [coeff_sub, coeff_cube, show X * F2 ^ 3 = X ^ 1 * F2 ^ 3 by simp, coeff_X_pow_mul_cube]
    have hc1 : (if 3 ∣ k then F1.coeff (k / 3) else 0) = 0 := by
      split_ifs with h3 <;> [exact coeff_eq_zero_of_natDegree_le h1d.le (by omega); rfl]
    have hc2 : (if 1 ≤ k ∧ 3 ∣ (k - 1) then F2.coeff ((k - 1) / 3) else 0) = 0 := by
      split_ifs with h3 <;> [exact coeff_eq_zero_of_degree_lt h2 (by omega); rfl]
    rw [hc1, hc2, sub_self]
/-- Class `n = 3m + 1`: `-B0` is automatically monic of exact degree `3m + 1` (zero drop). -/
theorem neg_B0_monic_deg_3m1 {m : ℕ} {F0 F1 : F3Poly} (h1m : F1.Monic) (h1d : F1.natDegree = m) (h0 : F0.natDegree ≤ m) :
    (-B0 F0 F1).Monic ∧ (-B0 F0 F1).natDegree = 3 * m + 1 := by
  have hrew : -B0 F0 F1 = X * F1 ^ 3 - F0 ^ 3 := by unfold B0; ring
  rw [hrew]; apply monic_and_natDegree_of_coeff
  · rw [coeff_sub, show X * F1 ^ 3 = X ^ 1 * F1 ^ 3 by simp, coeff_X_pow_mul_cube, coeff_cube]
    split_ifs <;> try omega
    rw [show (3 * m + 1 - 1) / 3 = m by omega, ← h1d, h1m.coeff_natDegree, sub_zero]
  · intro k hk
    rw [coeff_sub, show X * F1 ^ 3 = X ^ 1 * F1 ^ 3 by simp, coeff_X_pow_mul_cube, coeff_cube]
    have hc1 : (if 1 ≤ k ∧ 3 ∣ (k - 1) then F1.coeff ((k - 1) / 3) else 0) = 0 := by
      split_ifs with h3 <;> [exact coeff_eq_zero_of_natDegree_le h1d.le (by omega); rfl]
    have hc0 : (if 3 ∣ k then F0.coeff (k / 3) else 0) = 0 := by
      split_ifs with h3 <;> [exact coeff_eq_zero_of_natDegree_le h0 (by omega); rfl]
    rw [hc1, hc0, sub_self]
/-- Class `n = 3m + 2`: `f3Combine` is monic of exact degree `3m + 2`. -/
theorem f3Combine_monic_deg_3m2 {m : ℕ} {F0 F1 F2 : F3Poly} (h2m : F2.Monic) (h2d : F2.natDegree = m)
    (h0 : F0.natDegree ≤ m) (h1 : F1.natDegree ≤ m) :
    (f3Combine F0 F1 F2).Monic ∧ (f3Combine F0 F1 F2).natDegree = 3 * m + 2 := by
  apply monic_and_natDegree_of_coeff
  · rw [coeff_f3Combine, show (3 * m + 2) % 3 = 2 by omega, show (3 * m + 2) / 3 = m by omega]
    simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]; rw [← h2d, h2m.coeff_natDegree]
  · intro k hk; rw [coeff_f3Combine]; split_ifs with hmod0 hmod1
    · exact coeff_eq_zero_of_natDegree_le h0 (by omega)
    · exact coeff_eq_zero_of_natDegree_le h1 (by omega)
    · exact coeff_eq_zero_of_natDegree_le h2d.le (by omega)
/-- Class `n = 3m + 2`: `-Fprime` is automatically monic of exact degree `3m + 1` (zero drop). -/
theorem neg_Fprime_monic_deg_3m2 {m : ℕ} {F1 F2 : F3Poly} (h2m : F2.Monic) (h2d : F2.natDegree = m) (h1 : F1.natDegree ≤ m) :
    (-Fprime F1 F2).Monic ∧ (-Fprime F1 F2).natDegree = 3 * m + 1 := neg_B0_monic_deg_3m1 h2m h2d h1
/-- Class `n = 3m + 2`: `-A0` is automatically monic of exact degree `3m + 2` (zero drop). -/
theorem neg_A0_monic_deg_3m2 {m : ℕ} {F0 F2 : F3Poly} (h2m : F2.Monic) (h2d : F2.natDegree = m) (h0 : F0.natDegree ≤ m) :
    (-A0 F0 F2).Monic ∧ (-A0 F0 F2).natDegree = 3 * m + 2 := by
  have hrew : -A0 F0 F2 = X ^ 2 * F2 ^ 3 - F0 ^ 3 := by unfold A0; ring
  rw [hrew]; apply monic_and_natDegree_of_coeff
  · rw [coeff_sub, coeff_X_pow_mul_cube, coeff_cube]
    split_ifs <;> try omega
    rw [show (3 * m + 2 - 2) / 3 = m by omega, ← h2d, h2m.coeff_natDegree, sub_zero]
  · intro k hk; rw [coeff_sub, coeff_X_pow_mul_cube, coeff_cube]
    have hc2 : (if 2 ≤ k ∧ 3 ∣ (k - 2) then F2.coeff ((k - 2) / 3) else 0) = 0 := by
      split_ifs with h3 <;> [exact coeff_eq_zero_of_natDegree_le h2d.le (by omega); rfl]
    have hc0 : (if 3 ∣ k then F0.coeff (k / 3) else 0) = 0 := by
      split_ifs with h3 <;> [exact coeff_eq_zero_of_natDegree_le h0 (by omega); rfl]
    rw [hc2, hc0, sub_self]
/-- Universal non-cube derivative law: if `G` is monic and `3 ∤ deg G`, then `G' ≠ 0`. -/
theorem deriv_ne_zero_of_not_dvd_three {G : F3Poly} (hG : G.Monic) (h3 : ¬(3 ∣ G.natDegree)) : derivative G ≠ 0 := by
  intro h0
  have hpos : 1 ≤ G.natDegree := by
    by_contra hlt; exact h3 ((by omega : G.natDegree = 0) ▸ dvd_zero 3)
  have hc := congr_arg (fun p : F3Poly => p.coeff (G.natDegree - 1)) h0
  rw [coeff_derivative, coeff_zero, show G.natDegree - 1 + 1 = G.natDegree by omega,
    hG.coeff_natDegree, one_mul] at hc
  have hcast : ((G.natDegree : ℕ) : ZMod 3) = 0 := by
    rw [show G.natDegree = G.natDegree - 1 + 1 by omega, Nat.cast_add, Nat.cast_one]; exact hc
  exact h3 ((ZMod.natCast_eq_zero_iff G.natDegree 3).mp hcast)
/-- Universal Goldbach target derivative law: for `G ∈ M_n` with `3 ∤ n`, `(2 * G)' ≠ 0`. -/
theorem deriv_two_mul_ne_zero_of_not_dvd_three {G : F3Poly}
    (hG : G.Monic) (h3 : ¬(3 ∣ G.natDegree)) : derivative (2 * G) ≠ 0 := by
  rw [poly_two_eq_neg_one, neg_one_mul, map_neg]; exact neg_ne_zero.mpr (deriv_ne_zero_of_not_dvd_three hG h3)
/-- Corollary: neither `G` nor `2 * G` is a cube in `F_3[T]` when `3 ∤ deg G`. -/
theorem not_isCube_of_not_dvd_three {G : F3Poly} (hG : G.Monic) (h3 : ¬(3 ∣ G.natDegree)) :
    (∀ H : F3Poly, G ≠ H ^ 3) ∧ (∀ H : F3Poly, 2 * G ≠ H ^ 3) :=
  ⟨fun H hEq => deriv_ne_zero_of_not_dvd_three hG h3 (by rw [hEq, deriv_cube]),
   fun H hEq => deriv_two_mul_ne_zero_of_not_dvd_three hG h3 (by rw [hEq, deriv_cube])⟩
/-- Pure `T^1`-only reduction on `M_{3m+1}`: when `X ∣ F0` and `¬ X ∣ F1`,
`B0 = F0^3 - X F1^3` is divisible by `X` but never by `X^2` (zero `T^2` branch). -/
theorem three_m1_B0_X_exact_pow_one {F0 F1 : F3Poly} (_h1m : F1.Monic) (hX0 : X ∣ F0) (hX1 : ¬(X ∣ F1)) :
    X ∣ B0 F0 F1 ∧ ¬(X ^ 2 ∣ B0 F0 F1) := by
  have hX3 : X ^ 3 ∣ F0 ^ 3 := pow_dvd_pow_of_dvd hX0 3
  have hX2 : X ^ 2 ∣ F0 ^ 3 := dvd_trans ⟨X, by ring⟩ hX3
  refine ⟨dvd_sub (dvd_trans ⟨X ^ 2, by ring⟩ hX3) (dvd_mul_right X (F1 ^ 3)), fun hdiv => ?_⟩
  rcases (by simpa [B0, sub_sub_cancel] using dvd_sub hX2 hdiv : X ^ 2 ∣ X * F1 ^ 3) with ⟨q, hq⟩
  have hX_dvd : X ∣ F1 ^ 3 := ⟨q, mul_left_cancel₀ (X_ne_zero (R := ZMod 3))
    (by simpa [pow_two, mul_assoc] using hq)⟩
  exact hX1 (irreducible_X.prime.dvd_of_dvd_pow hX_dvd)
end AllMod3Completion

/-! ## Section 2: 5-Line Lagrange Matching-Subspace, Zero-Log-Loss Energy, & Composite Moments -/
section LagrangeMatchingSubspace
/-- Coordinate isomorphism `Polynomial.degreeLT K m ≃ₗ[K] (Fin m → K)`. -/
def degreeLTLinearEquiv (K : Type*) [Field K] (m : ℕ) : Polynomial.degreeLT K m ≃ₗ[K] (Fin m → K) where
  toFun p i := p.val.coeff i.val
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp
  invFun v := ⟨∑ i : Fin m, monomial i.val (v i), Polynomial.mem_degreeLT.mpr
    (lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr fun i _ =>
        lt_of_le_of_lt (degree_monomial_le _ _) (WithBot.coe_lt_coe.mpr i.isLt)))⟩
  left_inv p := by
    apply Subtype.ext; ext k; dsimp only; rw [coeff_finset_sum]; simp only [Polynomial.coeff_monomial]
    by_cases hk : k < m
    · rw [Finset.sum_eq_single ⟨k, hk⟩
        (fun b _ hb => by simp [show b.val ≠ k from fun h => hb (Fin.ext h)])
        (fun h => absurd (Finset.mem_univ _) h)]; simp
    · rw [Finset.sum_eq_zero fun b _ => by simp [show b.val ≠ k by omega]]
      exact (Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp p.2)
        (WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hk)))).symm
  right_inv v := by
    funext i; dsimp only; rw [coeff_finset_sum]; simp only [Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [show b.val ≠ i.val from fun h => hb (Fin.ext h)])
      (fun h => absurd (Finset.mem_univ _) h)]; simp
lemma finrank_degreeLT_eq (K : Type*) [Field K] (m : ℕ) : Module.finrank K (Polynomial.degreeLT K m) = m := by
  rw [(degreeLTLinearEquiv K m).finrank_eq, Module.finrank_fin_fun]
lemma finite_degreeLT (K : Type*) [Field K] (m : ℕ) : Module.Finite K (Polynomial.degreeLT K m) :=
  Module.Finite.equiv (degreeLTLinearEquiv K m).symm
/-- Linear evaluation map of degree-`< m` polynomials at `k` points `β : Fin k → K`. -/
def evalPolyLinear {K : Type*} [Field K] {k : ℕ} (β : Fin k → K) (m : ℕ) : Polynomial.degreeLT K m →ₗ[K] (Fin k → K) where
  toFun p t := p.val.eval (β t)
  map_add' _ _ := by ext t; simp [Polynomial.eval_add]
  map_smul' _ _ := by ext t; simp [Polynomial.eval_smul]
lemma prod_X_sub_C_dvd_of_eval_eq_zero {K : Type*} [Field K] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {β : ι → K} (hInj : Set.InjOn β s) {p : K[X]}
    (hzero : ∀ t ∈ s, p.eval (β t) = 0) : (∏ t ∈ s, (X - C (β t))) ∣ p := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rcases ih (hInj.mono (Finset.subset_insert a s))
        (fun t ht => hzero t (Finset.mem_insert_of_mem ht)) with ⟨q, hq⟩
      have hpa : ((∏ t ∈ s, (X - C (β t))) * q).eval (β a) = 0 := by
        rw [← hq]; exact hzero a (Finset.mem_insert_self a s)
      rw [eval_mul, eval_prod] at hpa
      have hprod_ne : (∏ t ∈ s, (X - C (β t)).eval (β a)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun t ht => by
          simp only [eval_sub, eval_X, eval_C]
          exact sub_ne_zero.mpr fun heq => ha (by
            rwa [hInj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem ht) heq])
      rcases Polynomial.dvd_iff_isRoot.mpr ((mul_eq_zero.mp hpa).resolve_left hprod_ne) with ⟨r, hr⟩
      rw [Finset.prod_insert ha, hq, hr]; exact ⟨r, by ring⟩
/-- Kernel isomorphism `degreeLT K (m - k) ≃ₗ[K] ker (evalPolyLinear β m)` for `k ≤ m`. -/
def kerEvalPolyEquiv {K : Type*} [Field K] {m k : ℕ} (hk : k ≤ m) {β : Fin k → K} (hβ : Function.Injective β) :
    Polynomial.degreeLT K (m - k) ≃ₗ[K] LinearMap.ker (evalPolyLinear β m) := by
  let Q : K[X] := ∏ t : Fin k, (X - C (β t))
  have hQm : Q.Monic := monic_prod_of_monic _ _ fun t _ => monic_X_sub_C (β t)
  have hQd : Q.natDegree = k := by
    dsimp [Q]; rw [natDegree_prod_of_monic _ _ fun t _ => monic_X_sub_C (β t)]; simp
  let mulQ : Polynomial.degreeLT K (m - k) →ₗ[K] LinearMap.ker (evalPolyLinear β m) :=
    { toFun := fun q => ⟨⟨q.val * Q, by
        rw [Polynomial.mem_degreeLT]
        by_cases hq0 : q.val = 0
        · simp [hq0]
        · have hqdeg : q.val.natDegree < m - k := by
            have := Polynomial.mem_degreeLT.mp q.2
            rw [Polynomial.degree_eq_natDegree hq0] at this; exact WithBot.coe_lt_coe.mp this
          rw [Polynomial.degree_eq_natDegree (mul_ne_zero hq0 hQm.ne_zero),
            Polynomial.natDegree_mul hq0 hQm.ne_zero, hQd]
          exact WithBot.coe_lt_coe.mpr (Nat.add_lt_of_lt_sub hqdeg)⟩, by
        rw [LinearMap.mem_ker]; funext t; change (q.val * Q).eval (β t) = 0
        rw [eval_mul, show Q.eval (β t) = 0 by
          dsimp [Q]; rw [eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp),
          mul_zero]⟩
      map_add' := fun _ _ => by apply Subtype.ext; apply Subtype.ext; dsimp; ring
      map_smul' := fun _ _ => by apply Subtype.ext; apply Subtype.ext; dsimp; simp }
  refine LinearEquiv.ofBijective mulQ ⟨fun _ _ hpq => Subtype.ext
    (mul_right_cancel₀ hQm.ne_zero (congr_arg (fun x => x.val.val) hpq)), fun ⟨⟨p, hp⟩, hker⟩ => ?_⟩
  rcases prod_X_sub_C_dvd_of_eval_eq_zero Finset.univ hβ.injOn (fun t _ => by
    simpa [evalPolyLinear] using congr_fun (LinearMap.mem_ker.mp hker) t) with ⟨q, hq⟩
  have hqmem : q ∈ Polynomial.degreeLT K (m - k) := by
    rw [Polynomial.mem_degreeLT]
    by_cases hq0 : q = 0
    · simp [hq0]
    · have hp0 : p ≠ 0 := by rw [hq]; exact mul_ne_zero hQm.ne_zero hq0
      have hpdeg : p.natDegree < m := by
        have hlt := Polynomial.mem_degreeLT.mp hp
        rw [Polynomial.degree_eq_natDegree hp0] at hlt; exact WithBot.coe_lt_coe.mp hlt
      have hmul : p.natDegree = k + q.natDegree := by
        rw [hq, Polynomial.natDegree_mul hQm.ne_zero hq0, hQd]
      have hlt_sub : q.natDegree < m - k := by omega
      rw [Polynomial.degree_eq_natDegree hq0]; exact WithBot.coe_lt_coe.mpr hlt_sub
  exact ⟨⟨q, hqmem⟩, by apply Subtype.ext; apply Subtype.ext; dsimp [mulQ]; rw [hq, mul_comm]⟩
/-- Fixed subspace of a matching involution `τ` on `Fin (2 * r) → K`. -/
def involutionFix (K : Type*) [Field K] {r : ℕ} (τ : Equiv.Perm (Fin (2 * r))) : Submodule K (Fin (2 * r) → K) where
  carrier := { w | ∀ j : Fin (2 * r), w j = w (τ j) }
  add_mem' ha hb j := by simp [ha j, hb j]
  zero_mem' _ := rfl
  smul_mem' _ _ ha j := by simp [ha j]
lemma finrank_involutionFix (K : Type*) [Field K] {r : ℕ} (τ : Equiv.Perm (Fin (2 * r)))
    (hinv : ∀ j, τ (τ j) = j) (hfp : ∀ j, τ j ≠ j) :
    Module.finrank K (involutionFix K τ) = r := by
  let S : Finset (Fin (2 * r)) := Finset.univ.filter (fun j => j < τ j)
  have hdisj : Disjoint S (S.image τ) := Finset.disjoint_left.mpr fun j hjS hjIm => by
    rcases Finset.mem_image.mp hjIm with ⟨k, hkS, rfl⟩; have h1 : τ k < τ (τ k) := (Finset.mem_filter.mp hjS).2
    rw [hinv k] at h1; exact lt_asymm (Finset.mem_filter.mp hkS).2 h1
  have hunion : S ∪ S.image τ = Finset.univ := by
    ext j; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true]
    rcases lt_trichotomy j (τ j) with hlt | heq | hgt
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
    · exact absurd heq.symm (hfp j)
    · exact Or.inr ⟨τ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hinv j]⟩, hinv j⟩
  have hScard : S.card = r := by
    have htot : (S ∪ S.image τ).card = 2 * r := by rw [hunion, Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective S τ.injective] at htot; omega
  have hmem_tau : ∀ j : Fin (2 * r), j ∉ S → τ j ∈ S := fun j hj => by
    have hgt : τ j < j := lt_of_le_of_ne
      (not_lt.mp fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)) (hfp j)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hinv j]⟩
  let e : involutionFix K τ ≃ₗ[K] ({ j : Fin (2 * r) // j ∈ S } → K) :=
    { toFun := fun w j => w.val j.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
      invFun := fun u => ⟨fun j => if h : j ∈ S then u ⟨j, h⟩ else u ⟨τ j, hmem_tau j h⟩, fun j => by
        by_cases hj : j ∈ S
        · have htj : τ j ∉ S := fun h =>
            Finset.disjoint_left.mp hdisj h (Finset.mem_image_of_mem τ hj)
          simp [hj, htj, hinv j]
        · simp [hj, hmem_tau j hj]⟩
      left_inv := fun w => Subtype.ext (funext fun j => by
        by_cases hj : j ∈ S <;> simp [hj, w.2 j])
      right_inv := fun u => funext fun j => by simp [j.2] }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hScard]
/-- Matching subspace `Λ({σ_i})` of `2r`-tuples of degree-`< m` polynomials whose evaluations at
each root `α_i` (`i : Fin δ`) satisfy the pairwise matching involution `σ_i`. -/
def matchingSubspace (K : Type*) [Field K] {r δ : ℕ} (m : ℕ) (α : Fin δ → K) (σ : Fin δ → Equiv.Perm (Fin (2 * r))) :
    Submodule K (Fin (2 * r) → Polynomial.degreeLT K m) where
  carrier := { b | ∀ (i : Fin δ) (j : Fin (2 * r)),
    (b j).val.eval (α i) = (b (σ i j)).val.eval (α i) }
  add_mem' ha hb i j := by simp [Polynomial.eval_add, ha i j, hb i j]
  zero_mem' _ _ := rfl
  smul_mem' _ _ ha i j := by simp [Polynomial.eval_smul, ha i j]
/-- Tuple evaluation map `(Fin (2r) → degreeLT K m) →ₗ[K] (Fin k → Fin (2r) → K)`. -/
def evalTupleLinear {K : Type*} [Field K] {r k : ℕ} (m : ℕ) (β : Fin k → K) :
    (Fin (2 * r) → Polynomial.degreeLT K m) →ₗ[K] (Fin k → Fin (2 * r) → K) where
  toFun b t j := (b j).val.eval (β t)
  map_add' _ _ := by ext t j; simp [Polynomial.eval_add]
  map_smul' _ _ := by ext t j; simp [Polynomial.eval_smul]
lemma finrank_ker_evalTuple_aux {K : Type*} [Field K] {r m k : ℕ}
    {β : Fin k → K} (e1 : LinearMap.ker (evalPolyLinear β m) ≃ₗ[K] (Fin (m - k) → K)) :
    Module.finrank K (LinearMap.ker (evalTupleLinear (r := r) m β)) = 2 * r * (m - k) := by
  let e : LinearMap.ker (evalTupleLinear (r := r) m β) ≃ₗ[K] (Fin (2 * r) × Fin (m - k) → K) :=
    { toFun := fun b p => e1 ⟨b.val p.1, LinearMap.mem_ker.mpr (funext fun t =>
        congr_fun (congr_fun (LinearMap.mem_ker.mp b.2) t) p.1)⟩ p.2
      map_add' := fun b1 b2 => by
        ext p; exact congr_fun (e1.map_add ⟨b1.val p.1, _⟩ ⟨b2.val p.1, _⟩) p.2
      map_smul' := fun c b => by
        ext p; exact congr_fun (e1.map_smul c ⟨b.val p.1, _⟩) p.2
      invFun := fun v => ⟨fun j => (e1.symm (fun i => v (j, i))).val,
        LinearMap.mem_ker.mpr (funext fun t => funext fun j =>
          congr_fun (LinearMap.mem_ker.mp (e1.symm (fun i => v (j, i))).2) t)⟩
      left_inv := fun b => Subtype.ext (funext fun j => by
        have h := e1.symm_apply_apply ⟨b.val j, LinearMap.mem_ker.mpr (funext fun t =>
          congr_fun (congr_fun (LinearMap.mem_ker.mp b.2) t) j)⟩
        exact congr_arg Subtype.val h)
      right_inv := fun v => funext fun ⟨j, i⟩ =>
        congr_fun (e1.apply_symm_apply (fun t => v (j, t))) i }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]
lemma finrank_ker_evalTuple {K : Type*} [Field K] {r m k : ℕ} (hk : k ≤ m) {β : Fin k → K} (hβ : Function.Injective β) :
    Module.finrank K (LinearMap.ker (evalTupleLinear (r := r) m β)) = 2 * r * (m - k) :=
  finrank_ker_evalTuple_aux ((kerEvalPolyEquiv hk hβ).symm.trans (degreeLTLinearEquiv K (m - k)))
/-- Fiberwise product matching target subspace in `Fin k → Fin (2r) → K`. -/
def piInvolutionFix (K : Type*) [Field K] {r k : ℕ} (τ : Fin k → Equiv.Perm (Fin (2 * r))) :
    Submodule K (Fin k → Fin (2 * r) → K) where
  carrier := { v | ∀ (t : Fin k) (j : Fin (2 * r)), v t j = v t (τ t j) }
  add_mem' ha hb t j := by simp [ha t j, hb t j]
  zero_mem' _ _ := rfl
  smul_mem' _ _ ha t j := by simp [ha t j]
lemma finrank_piInvolutionFix (K : Type*) [Field K] {r k : ℕ} (τ : Fin k → Equiv.Perm (Fin (2 * r)))
    (hinv : ∀ t j, τ t (τ t j) = j) (hfp : ∀ t j, τ t j ≠ j) :
    Module.finrank K (piInvolutionFix K τ) = r * k := by
  have : ∀ t, Module.Free K (involutionFix K (τ t)) := fun t =>
    Module.Free.of_basis (Module.Basis.ofVectorSpace K _)
  let e : piInvolutionFix K τ ≃ₗ[K] (∀ t : Fin k, involutionFix K (τ t)) :=
    { toFun := fun v t => ⟨v.val t, v.2 t⟩, map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl, invFun := fun u => ⟨fun t => (u t).val, fun t => (u t).2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simp_rw [fun t => finrank_involutionFix K (τ t) (hinv t) (hfp t)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
lemma lagrange_rank_nullity_aux {K : Type*} [Field K] {V W : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    (E : V →ₗ[K] W) (Λ : Submodule K V) (T : Submodule K W)
    (hmap : ∀ b ∈ Λ, E b ∈ T) :
    Module.finrank K Λ ≤ Module.finrank K T + Module.finrank K (LinearMap.ker E) := by
  let Eres : Λ →ₗ[K] W := E.comp Λ.subtype
  have hrn : Module.finrank K (LinearMap.range Eres) + Module.finrank K (LinearMap.ker Eres) =
      Module.finrank K Λ := LinearMap.finrank_range_add_finrank_ker Eres
  let kerInj : LinearMap.ker Eres →ₗ[K] LinearMap.ker E :=
    { toFun := fun x => ⟨x.val.val, LinearMap.mem_ker.mp x.2⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hker_le : Module.finrank K (LinearMap.ker Eres) ≤ Module.finrank K (LinearMap.ker E) :=
    LinearMap.finrank_le_finrank_of_injective (f := kerInj) fun _ _ h =>
      Subtype.ext (Subtype.ext (congr_arg (fun y : LinearMap.ker E => y.val) h))
  have hrange_le : Module.finrank K (LinearMap.range Eres) ≤ Module.finrank K T :=
    Submodule.finrank_mono (by rintro _ ⟨⟨b, hb⟩, rfl⟩; exact hmap b hb)
  omega
/-- **5-Line Lagrange-Interpolation Matching-Subspace Theorem (`r ≥ 1`, all `m, δ`)**:
Over any field `K` with `δ` distinct evaluation points `α` and fixed-point-free matching
involutions `σ_i`, `finrank_K Λ ≤ max (r * m) (2 * r * m - r * δ)`. -/
theorem lagrange_matching_finrank_le {K : Type*} [Field K] {r m δ : ℕ} {α : Fin δ → K} (hα : Function.Injective α)
    {σ : Fin δ → Equiv.Perm (Fin (2 * r))}
    (hinv : ∀ i j, σ i (σ i j) = j) (hfp : ∀ i j, σ i j ≠ j) :
    Module.finrank K (matchingSubspace K m α σ) ≤ max (r * m) (2 * r * m - r * δ) := by
  have : Module.Finite K (Polynomial.degreeLT K m) := finite_degreeLT K m
  let k : ℕ := min m δ
  let liftIdx : Fin k → Fin δ := fun t => ⟨t.val, lt_of_lt_of_le t.isLt (min_le_right m δ)⟩
  let β : Fin k → K := fun t => α (liftIdx t)
  have hβ : Function.Injective β := fun t1 t2 h => by
    have h1 : liftIdx t1 = liftIdx t2 := hα h
    exact Fin.ext (congr_arg (fun x : Fin δ => x.val) h1)
  have hcomb : Module.finrank K (matchingSubspace K m α σ) ≤ r * k + 2 * r * (m - k) := by
    have h1 := lagrange_rank_nullity_aux (evalTupleLinear (r := r) m β)
      (matchingSubspace K m α σ) (piInvolutionFix K fun t => σ (liftIdx t))
      (fun b hb t j => hb (liftIdx t) j)
    rw [finrank_piInvolutionFix K (fun t => σ (liftIdx t)) (fun t => hinv _) (fun t => hfp _),
      finrank_ker_evalTuple (r := r) (min_le_left m δ) hβ] at h1
    exact h1
  refine le_trans hcomb ?_
  by_cases hdm : δ ≤ m
  · rw [show k = δ from min_eq_right hdm]
    have h2 : 2 * r * m = r * m + r * m := by ring
    have h3 : r * δ ≤ r * m := Nat.mul_le_mul_left r hdm
    have hcalc : r * δ + 2 * r * (m - δ) = 2 * r * m - r * δ := by
      have h4 : 2 * r * (m - δ) = 2 * r * m - 2 * r * δ := Nat.mul_sub_left_distrib (2 * r) m δ
      have h5 : 2 * r * δ = r * δ + r * δ := by ring
      omega
    rw [hcalc]; exact le_max_right _ _
  · rw [show k = m from min_eq_left (le_of_not_ge hdm), Nat.sub_self, mul_zero, add_zero]
    exact le_max_left _ _
lemma linearIndependent_baseChange {F K : Type*} [Field F] [Field K] [Algebra F K]
    {ι Idx : Type*} {v : ι → (Idx → F)} (hv : LinearIndependent F v) :
    LinearIndependent K (fun a idx => algebraMap F K (v a idx)) := by
  rw [linearIndependent_iff'] at hv ⊢
  intro s g hsum a ha
  let bK := Module.Basis.ofVectorSpace F K; apply bK.repr.injective; rw [map_zero]; ext t
  have hF : ∑ i ∈ s, (bK.repr (g i) t) • v i = 0 := by
    funext idx
    have hidx := congr_fun hsum idx
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hidx ⊢
    have hmap := congr_arg (fun x : K => Finsupp.applyAddHom t (bK.repr x)) hidx
    rw [map_zero, map_zero, map_sum, map_sum] at hmap
    rw [← hmap]; refine Finset.sum_congr rfl fun i _ => ?_
    have hsmul : g i * algebraMap F K (v i idx) = (v i idx) • g i := by
      rw [Algebra.smul_def, mul_comm]
    change bK.repr (g i) t * v i idx = bK.repr (g i * algebraMap F K (v i idx)) t
    rw [hsmul, LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  exact hv s (fun i => bK.repr (g i) t) hF a ha
/-- `F`-matching subspace defined by evaluation at `δ` roots `α : Fin δ → K` in an extension field `K` of `F`. -/
def matchingSubspaceBase (F K : Type*) [Field F] [Field K] [Algebra F K] {r δ : ℕ} (m : ℕ)
    (α : Fin δ → K) (σ : Fin δ → Equiv.Perm (Fin (2 * r))) :
    Submodule F (Fin (2 * r) → Polynomial.degreeLT F m) where
  carrier := { b | ∀ (i : Fin δ) (j : Fin (2 * r)),
    ((b j).val.map (algebraMap F K)).eval (α i) = ((b (σ i j)).val.map (algebraMap F K)).eval (α i) }
  add_mem' ha hb i j := by simp [Polynomial.map_add, Polynomial.eval_add, ha i j, hb i j]
  zero_mem' _ _ := by simp
  smul_mem' c _ ha i j := by
    have hsm : ∀ p : F[X], ((c • p).map (algebraMap F K)).eval (α i) =
        algebraMap F K c * (p.map (algebraMap F K)).eval (α i) := fun p => by
      rw [Polynomial.smul_eq_C_mul, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.eval_mul, Polynomial.eval_C]
    simp only [Pi.smul_apply, Submodule.coe_smul_of_tower, hsm, ha i j]
/-- `ZMod 3`-matching subspace specialization. -/
abbrev matchingSubspaceF3 (K : Type*) [Field K] [Algebra (ZMod 3) K] {r δ : ℕ} (m : ℕ)
    (α : Fin δ → K) (σ : Fin δ → Equiv.Perm (Fin (2 * r))) := matchingSubspaceBase (ZMod 3) K m α σ
/-- Coordinate flattening `(Fin (2r) → degreeLT K m) ≃ₗ[K] (Fin (2r) × Fin m → K)`. -/
def tupleCoordEquiv (K : Type*) [Field K] (r m : ℕ) :
    (Fin (2 * r) → Polynomial.degreeLT K m) ≃ₗ[K] (Fin (2 * r) × Fin m → K) where
  toFun f p := (f p.1).val.coeff p.2.val
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  invFun v j := (degreeLTLinearEquiv K m).symm (fun k => v (j, k))
  left_inv f := funext fun j => (degreeLTLinearEquiv K m).symm_apply_apply (f j)
  right_inv v := funext fun ⟨j, k⟩ =>
    congr_fun ((degreeLTLinearEquiv K m).apply_symm_apply (fun t => v (j, t))) k
lemma finrank_matching_base_le (F K : Type*) [Field F] [Field K] [Algebra F K] {r δ : ℕ} (m : ℕ)
    {α : Fin δ → K} (hα : Function.Injective α)
    {σ : Fin δ → Equiv.Perm (Fin (2 * r))}
    (hinv : ∀ i j, σ i (σ i j) = j) (hfp : ∀ i j, σ i j ≠ j) :
    Module.finrank F (matchingSubspaceBase F K m α σ) ≤
      max (r * m) (2 * r * m - r * δ) := by
  have : Module.Finite F (Polynomial.degreeLT F m) := finite_degreeLT F m
  have : Module.Finite K (Polynomial.degreeLT K m) := finite_degreeLT K m
  let bF := Module.Basis.ofVectorSpace F (matchingSubspaceBase F K m α σ)
  have : Finite (Module.Basis.ofVectorSpaceIndex F (matchingSubspaceBase F K m α σ)) :=
    Module.Finite.finite_basis bF
  let _ : Fintype (Module.Basis.ofVectorSpaceIndex F (matchingSubspaceBase F K m α σ)) :=
    Fintype.ofFinite _
  let cF := tupleCoordEquiv F r m; let cK := tupleCoordEquiv K r m
  let lift : matchingSubspaceBase F K m α σ → matchingSubspace K m α σ := fun x =>
    ⟨fun j => ⟨(x.val j).val.map (algebraMap F K), Polynomial.mem_degreeLT.mpr
      (lt_of_le_of_lt Polynomial.degree_map_le (Polynomial.mem_degreeLT.mp (x.val j).2))⟩, x.2⟩
  have hlinF : LinearIndependent F (fun a => cF (bF a).val) :=
    bF.linearIndependent.map' (cF.toLinearMap.comp (matchingSubspaceBase F K m α σ).subtype)
      (by rw [Submodule.eq_bot_iff]; intro _ hx; exact Subtype.ext (cF.map_eq_zero_iff.mp (LinearMap.mem_ker.mp hx)))
  have hlinK_coord : LinearIndependent K (fun a => cK (lift (bF a)).val) := by
    have hfun : (fun a => cK (lift (bF a)).val) =
        fun a idx => algebraMap F K (cF (bF a).val idx) := by
      funext a ⟨j, k⟩; simp [cK, cF, tupleCoordEquiv, lift, Polynomial.coeff_map]
    rw [hfun]; exact linearIndependent_baseChange hlinF
  have hlinK : LinearIndependent K (fun a => lift (bF a)) :=
    LinearIndependent.of_comp (cK.toLinearMap.comp (matchingSubspace K m α σ).subtype) hlinK_coord
  have hle : Module.finrank F (matchingSubspaceBase F K m α σ) ≤
      Module.finrank K (matchingSubspace K m α σ) := by
    rw [Module.finrank_eq_card_basis bF]; exact hlinK.fintype_card_le_finrank
  exact le_trans hle (lagrange_matching_finrank_le hα hinv hfp)
lemma finrank_matching_F3_le {K : Type*} [Field K] [Algebra (ZMod 3) K] {r δ : ℕ} (m : ℕ)
    {α : Fin δ → K} (hα : Function.Injective α)
    {σ : Fin δ → Equiv.Perm (Fin (2 * r))}
    (hinv : ∀ i j, σ i (σ i j) = j) (hfp : ∀ i j, σ i j ≠ j) :
    Module.finrank (ZMod 3) (matchingSubspaceF3 K m α σ) ≤ max (r * m) (2 * r * m - r * δ) :=
  finrank_matching_base_le (ZMod 3) K m hα hinv hfp
/-- **Cardinality Bound over `F_3` (`B = 3^m`, `|d| = 3^δ`)**: `|Λ| ≤ max (B^r, B^{2r} / |d|^r)` in exact integer form. -/
theorem card_matching_subspace_le_F3 {K : Type*} [Field K] [Algebra (ZMod 3) K] {r δ : ℕ} (m : ℕ)
    {α : Fin δ → K} (hα : Function.Injective α)
    {σ : Fin δ → Equiv.Perm (Fin (2 * r))}
    (hinv : ∀ i j, σ i (σ i j) = j) (hfp : ∀ i j, σ i j ≠ j) :
    Nat.card (matchingSubspaceF3 K m α σ) ≤
      if δ ≤ m then 3 ^ (2 * r * m - r * δ) else 3 ^ (r * m) := by
  have : Module.Finite (ZMod 3) (Polynomial.degreeLT (ZMod 3) m) := finite_degreeLT (ZMod 3) m
  have : Finite (matchingSubspaceF3 K m α σ) := Module.finite_of_finite (ZMod 3)
  let _ : Fintype (matchingSubspaceF3 K m α σ) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card]
  have hfr := finrank_matching_F3_le m hα hinv hfp
  have h2rm : 2 * r * m = r * m + r * m := by ring
  split_ifs with hdm
  · apply Nat.pow_le_pow_right (by norm_num)
    exact le_trans hfr (max_le (by have := Nat.mul_le_mul_left r hdm; omega) le_rfl)
  · apply Nat.pow_le_pow_right (by norm_num)
    exact le_trans hfr (max_le le_rfl (by have := Nat.mul_le_mul_left r (le_of_not_ge hdm); omega))
/-- Product-form cardinality bound: `|Λ| * min (B^r) (|d|^r) ≤ B^(2*r)` for `B = 3^m`, `|d| = 3^δ`. -/
theorem card_matching_subspace_mul_le_F3 {K : Type*} [Field K] [Algebra (ZMod 3) K] {r δ : ℕ}
    (m : ℕ) {α : Fin δ → K} (hα : Function.Injective α)
    {σ : Fin δ → Equiv.Perm (Fin (2 * r))}
    (hinv : ∀ i j, σ i (σ i j) = j) (hfp : ∀ i j, σ i j ≠ j) :
    Nat.card (matchingSubspaceF3 K m α σ) * min ((3 ^ m) ^ r) ((3 ^ δ) ^ r) ≤
      (3 ^ m) ^ (2 * r) := by
  have hcard := card_matching_subspace_le_F3 m hα hinv hfp
  have h2rm : 2 * r * m = r * m + r * m := by ring
  by_cases hdm : δ ≤ m
  · simp only [hdm, ↓reduceIte] at hcard
    rw [min_eq_right (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) hdm) r)]
    calc Nat.card (matchingSubspaceF3 K m α σ) * (3 ^ δ) ^ r
        ≤ 3 ^ (2 * r * m - r * δ) * 3 ^ (r * δ) := by
          rw [← pow_mul, mul_comm δ r]; exact Nat.mul_le_mul_right _ hcard
      _ = 3 ^ (2 * r * m - r * δ + r * δ) := (pow_add 3 _ _).symm
      _ = (3 ^ m) ^ (2 * r) := by
          have hle : r * δ ≤ 2 * r * m := by have := Nat.mul_le_mul_left r hdm; omega
          rw [Nat.sub_add_cancel hle, ← pow_mul, mul_comm m (2 * r)]
  · simp only [hdm, ↓reduceIte] at hcard
    rw [min_eq_left (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) (le_of_not_ge hdm)) r)]
    calc Nat.card (matchingSubspaceF3 K m α σ) * (3 ^ m) ^ r
        ≤ 3 ^ (r * m) * 3 ^ (r * m) := by
          rw [← pow_mul, mul_comm m r]; exact Nat.mul_le_mul_right _ hcard
      _ = (3 ^ m) ^ (2 * r) := by rw [← pow_add, ← pow_mul]; congr 1; ring
lemma eq_cube_of_deriv_eq_zero_F3 {p : F3Poly} (hdp0 : derivative p = 0) : ∃ g : F3Poly, p = g ^ 3 := by
  refine ⟨∑ k ∈ Finset.range (p.natDegree / 3 + 1), monomial k (p.coeff (3 * k)), ?_⟩
  ext n; rw [coeff_cube]; split_ifs with h3
  · rcases h3 with ⟨m, rfl⟩
    rw [Nat.mul_div_cancel_left m (by norm_num : 0 < 3), coeff_finset_sum]
    simp only [Polynomial.coeff_monomial]
    by_cases hm : m < p.natDegree / 3 + 1
    · rw [Finset.sum_eq_single m (fun _ _ hbm => by simp [hbm])
        (fun h => absurd (Finset.mem_range.mpr hm) h)]; simp
    · rw [Finset.sum_eq_zero fun b hb => by
        have := Finset.mem_range.mp hb; simp [show b ≠ m by omega]]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · have hn_pos : 1 ≤ n := by
      by_contra h0; exact h3 ((by omega : n = 0) ▸ dvd_zero 3)
    have hc := congr_arg (fun f : F3Poly => f.coeff (n - 1)) hdp0
    rw [coeff_derivative, coeff_zero, show n - 1 + 1 = n by omega] at hc
    have hcast_ne : ((n - 1 : ℕ) : ZMod 3) + 1 ≠ 0 := fun hz => by
      have hcast : ((n : ℕ) : ZMod 3) = 0 := by
        rw [show n = n - 1 + 1 by omega, Nat.cast_add, Nat.cast_one]; exact hz
      exact h3 ((ZMod.natCast_eq_zero_iff n 3).mp hcast)
    exact (mul_eq_zero.mp hc).resolve_right hcast_ne
lemma separable_of_squarefree_F3 {d : F3Poly} (hd_sf : Squarefree d) : d.Separable := by
  rw [Polynomial.Separable]; by_contra hnc
  have hnu : ¬ IsUnit (EuclideanDomain.gcd d (derivative d)) := fun hu => by
    obtain ⟨u, hu_eq⟩ := hu.exists_left_inv
    exact hnc ⟨u * EuclideanDomain.gcdA d (derivative d),
      u * EuclideanDomain.gcdB d (derivative d), by
      rw [show (u * EuclideanDomain.gcdA d (derivative d)) * d +
          (u * EuclideanDomain.gcdB d (derivative d)) * derivative d =
          u * (d * EuclideanDomain.gcdA d (derivative d) +
            derivative d * EuclideanDomain.gcdB d (derivative d)) by ring,
        ← EuclideanDomain.gcd_eq_gcd_ab, hu_eq]⟩
  have hne : EuclideanDomain.gcd d (derivative d) ≠ 0 := fun h0 =>
    hd_sf.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hne
  rcases dvd_trans hp_dvd (EuclideanDomain.gcd_dvd_left _ _) with ⟨q, hq⟩
  have hpdd : p ∣ derivative d := dvd_trans hp_dvd (EuclideanDomain.gcd_dvd_right _ _); rw [hq, derivative_mul] at hpdd
  have hp_mul : p ∣ derivative p * q := by
    simpa [add_sub_cancel_right] using dvd_sub hpdd (dvd_mul_right p (derivative q))
  rcases hp_irr.prime.dvd_or_dvd hp_mul with hpdp | ⟨r, rfl⟩
  · have hp_deg_ne : p.natDegree ≠ 0 := fun hz => hp_irr.not_isUnit (by
      rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hp_irr.ne_zero, hz]; rfl)
    have hdp0 : derivative p = 0 := by
      by_contra hdpne
      have := Polynomial.natDegree_le_of_dvd hpdp hdpne
      have := Polynomial.natDegree_derivative_lt hp_deg_ne; omega
    rcases eq_cube_of_deriv_eq_zero_F3 hdp0 with ⟨g, rfl⟩
    have hgu : IsUnit g ∨ IsUnit (g ^ 2) := hp_irr.isUnit_or_isUnit (by ring : g ^ 3 = g * g ^ 2)
    have hgu' : IsUnit g := hgu.elim id fun h => by
      rcases h.exists_right_inv with ⟨v, hv⟩
      exact isUnit_iff_exists_inv.mpr ⟨g * v, by linear_combination hv⟩
    exact hp_irr.not_isUnit (hgu'.pow 3)
  · exact hp_irr.not_isUnit (hd_sf p ⟨r, by rw [hq]; ring⟩)
/-- Every squarefree `d : F3Poly` of degree `δ` splits into `δ` distinct roots
in `d.SplittingField`, bridging congruence matchings mod `P ∣ d` to `matchingSubspaceF3`. -/
theorem exists_distinct_roots_splittingField_F3 {d : F3Poly} {δ : ℕ} (hd_sf : Squarefree d) (hd_deg : d.natDegree = δ) :
    ∃ α : Fin δ → d.SplittingField, Function.Injective α ∧
      ∀ i : Fin δ, (d.map (algebraMap (ZMod 3) d.SplittingField)).eval (α i) = 0 := by
  let dK := d.map (algebraMap (ZMod 3) d.SplittingField)
  have hnodup : dK.roots.Nodup := Polynomial.nodup_roots (separable_of_squarefree_F3 hd_sf).map
  have hcard : dK.roots.toFinset.card = δ := by
    rw [Multiset.toFinset_card_of_nodup hnodup,
      ← (Polynomial.SplittingField.splits d).natDegree_eq_card_roots,
      Polynomial.natDegree_map_eq_of_injective (algebraMap (ZMod 3) d.SplittingField).injective,
      hd_deg]
  let e : Fin δ ≃ dK.roots.toFinset := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  refine ⟨fun i => (e i).val, fun _ _ h => e.injective (Subtype.ext h), fun i =>
    (Polynomial.mem_roots (Polynomial.map_ne_zero hd_sf.ne_zero)).mp
      (Multiset.mem_toFinset.mp (e i).2)⟩
end LagrangeMatchingSubspace

/-! ## Section 2.2: Zero-Log-Loss Shifted-Interval Burgess Energy Bound (`E ≤ 2 |A| H`) -/
section ShiftedIntervalEnergy
/-- Finite set of all `F_3[T]` polynomials of `degree < k` (cardinality `3^k`). -/
def polyDegLTFinset (k : ℕ) : Finset F3Poly :=
  Finset.univ.image (fun v : Fin k → ZMod 3 => ∑ i : Fin k, monomial i.val (v i))
lemma mem_polyDegLTFinset {k : ℕ} {p : F3Poly} : p ∈ polyDegLTFinset k ↔ p.degree < (k : WithBot ℕ) := by
  unfold polyDegLTFinset; rw [Finset.mem_image]; constructor
  · rintro ⟨v, _, rfl⟩
    exact Polynomial.mem_degreeLT.mp ((degreeLTLinearEquiv (ZMod 3) k).symm v).2
  · intro hp
    exact ⟨fun i => p.coeff i.val, Finset.mem_univ _, congr_arg Subtype.val
      ((degreeLTLinearEquiv (ZMod 3) k).symm_apply_apply ⟨p, Polynomial.mem_degreeLT.mpr hp⟩)⟩
lemma card_polyDegLTFinset (k : ℕ) : (polyDegLTFinset k).card = 3 ^ k := by
  unfold polyDegLTFinset
  have hinj : Function.Injective (fun v : Fin k → ZMod 3 => ∑ i : Fin k, monomial i.val (v i)) :=
    fun _ _ h => (degreeLTLinearEquiv (ZMod 3) k).symm.injective (Subtype.ext h)
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
    ZMod.card, Fintype.card_fin]
/-- Finite set `M_d` of all monic polynomials of exact degree `d` in `F_3[T]` (`|M_d| = 3^d`). -/
def monicsFinset (d : ℕ) : Finset F3Poly := (polyDegLTFinset d).image (fun r => X ^ d + r)
lemma mem_monicsFinset {d : ℕ} {f : F3Poly} : f ∈ monicsFinset d ↔ f.Monic ∧ f.natDegree = d := by
  unfold monicsFinset; rw [Finset.mem_image]; constructor
  · rintro ⟨r, hr, rfl⟩
    have hlt := mem_polyDegLTFinset.mp hr; apply monic_and_natDegree_of_coeff
    · rw [coeff_add, coeff_X_pow]; simp only [↓reduceIte]
      rw [coeff_eq_zero_of_degree_lt hlt le_rfl, add_zero]
    · intro k hk
      rw [coeff_add, coeff_X_pow, ite_eq_right_iff.mpr (by omega),
        coeff_eq_zero_of_degree_lt hlt (le_of_lt hk), add_zero]
  · rintro ⟨hfm, hfd⟩
    refine ⟨f - X ^ d, mem_polyDegLTFinset.mpr ?_, by ring⟩
    rw [Polynomial.degree_lt_iff_coeff_zero]; intro k hk; rw [coeff_sub, coeff_X_pow]
    by_cases hkd : k = d
    · subst hkd; simp only [↓reduceIte]; rw [← hfd, hfm.coeff_natDegree, sub_self]
    · rw [ite_eq_right_iff.mpr (by omega), coeff_eq_zero_of_natDegree_le hfd.le (by omega), sub_self]
lemma card_monicsFinset (d : ℕ) : (monicsFinset d).card = 3 ^ d := by
  unfold monicsFinset
  rw [Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h), card_polyDegLTFinset]
lemma degree_sub_monics_lt {d : ℕ} {f g : F3Poly}
    (hf : f ∈ monicsFinset d) (hg : g ∈ monicsFinset d) : (f - g).degree < (d : WithBot ℕ) := by
  rcases mem_monicsFinset.mp hf with ⟨hfm, hfd⟩; rcases mem_monicsFinset.mp hg with ⟨hgm, hgd⟩
  rw [Polynomial.degree_lt_iff_coeff_zero]; intro k hk; rw [coeff_sub]
  by_cases hkd : k = d
  · subst hkd
    have hcf : f.coeff k = 1 := by rw [← hfd, hfm.coeff_natDegree]
    have hcg : g.coeff k = 1 := by rw [← hgd, hgm.coeff_natDegree]
    rw [hcf, hcg, sub_self]
  · rw [coeff_eq_zero_of_natDegree_le hfd.le (by omega),
      coeff_eq_zero_of_natDegree_le hgd.le (by omega), sub_self]
lemma eq_zero_of_dvd_of_degree_lt {M p : F3Poly} (_hMm : M.Monic)
    (hdiv : M ∣ p) (hlt : p.degree < (M.natDegree : WithBot ℕ)) : p = 0 := by
  by_contra hp0
  have hle := Polynomial.natDegree_le_of_dvd hdiv hp0; rw [Polynomial.degree_eq_natDegree hp0] at hlt
  have : p.natDegree < M.natDegree := WithBot.coe_lt_coe.mp hlt; omega
/-- Shifted-interval Burgess collision set `{(a, F0, a', F0') : a'(F0 + Γ) ≡ a(F0' + Γ) (mod M)}`. -/
def energyPairs (M Γ : F3Poly) (A V : Finset F3Poly) : Finset ((F3Poly × F3Poly) × (F3Poly × F3Poly)) :=
  ((A ×ˢ V) ×ˢ (A ×ˢ V)).filter fun p => M ∣ (p.2.1 * (p.1.2 + Γ) - p.1.1 * (p.2.2 + Γ))
/-- Multiplicities `ν(y) = #{(a, F0) ∈ A × V : F0 + Γ ≡ a * y (mod M)}` on residues `deg y < D`. -/
def nuCount (M Γ : F3Poly) (A V : Finset F3Poly) (y : F3Poly) : ℕ := ((A ×ˢ V).filter fun p => M ∣ (p.2 + Γ - p.1 * y)).card
lemma sum_nuCount_sq_eq_energyPairs {M Γ : F3Poly} {D : ℕ} (hMm : M.Monic) (hMd : M.natDegree = D)
    {A V : Finset F3Poly} (hA_copM : ∀ a ∈ A, IsCoprime a M) :
    ∑ y ∈ polyDegLTFinset D, (nuCount M Γ A V y) ^ 2 = (energyPairs M Γ A V).card := by
  have huniq : ∀ p ∈ A ×ˢ V, ∃! y ∈ polyDegLTFinset D, M ∣ (p.2 + Γ - p.1 * y) := by
    intro ⟨a, F0⟩ hp; rcases Finset.mem_product.mp hp with ⟨ha, _⟩
    rcases hA_copM a ha with ⟨u, v, huv⟩; let y0 : F3Poly := ((F0 + Γ) * u) %ₘ M
    have hy0_lt : y0.degree < (D : WithBot ℕ) := by
      rw [← hMd, ← Polynomial.degree_eq_natDegree hMm.ne_zero]; exact Polynomial.degree_modByMonic_lt _ hMm
    have hy0_dvd : M ∣ (F0 + Γ - a * y0) := by
      have hmod := Polynomial.modByMonic_add_div ((F0 + Γ) * u) M
      refine ⟨(F0 + Γ) * v + a * (((F0 + Γ) * u) /ₘ M), ?_⟩
      have h1 : F0 + Γ = (F0 + Γ) * (u * a + v * M) := by rw [huv, mul_one]
      have h2 : a * ((F0 + Γ) * u) = a * y0 + M * (a * (((F0 + Γ) * u) /ₘ M)) := by
        calc a * ((F0 + Γ) * u) = a * (y0 + M * (((F0 + Γ) * u) /ₘ M)) := by rw [hmod]
          _ = a * y0 + M * (a * (((F0 + Γ) * u) /ₘ M)) := by ring
      calc F0 + Γ - a * y0 = (F0 + Γ) * (u * a + v * M) - a * y0 := by rw [← h1]
        _ = a * ((F0 + Γ) * u) - a * y0 + M * ((F0 + Γ) * v) := by ring
        _ = M * ((F0 + Γ) * v + a * (((F0 + Γ) * u) /ₘ M)) := by rw [h2]; ring
    refine ⟨y0, ⟨mem_polyDegLTFinset.mpr hy0_lt, hy0_dvd⟩, fun y ⟨hy_mem, hy_dvd⟩ => ?_⟩
    have hdiff : M ∣ a * (y - y0) := by
      simpa [mul_sub, sub_sub_sub_cancel_left] using dvd_sub hy0_dvd hy_dvd
    have hM_dvd : M ∣ (y - y0) := (hA_copM a ha).symm.dvd_of_dvd_mul_left hdiff
    have hdeg_lt : (y - y0).degree < (M.natDegree : WithBot ℕ) := by
      rw [hMd]; exact lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
        (max_lt (mem_polyDegLTFinset.mp hy_mem) hy0_lt)
    exact sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt hMm hM_dvd hdeg_lt)
  have hsq : ∀ y ∈ polyDegLTFinset D, (nuCount M Γ A V y) ^ 2 =
      (((A ×ˢ V) ×ˢ (A ×ˢ V)).filter fun q =>
        M ∣ (q.1.2 + Γ - q.1.1 * y) ∧ M ∣ (q.2.2 + Γ - q.2.1 * y)).card := fun y _ => by
    unfold nuCount; rw [sq, ← Finset.card_product]
    congr 1; ext ⟨p1, p2⟩; simp [and_assoc, and_left_comm]
  rw [Finset.sum_congr rfl hsq, ← Finset.card_biUnion]
  · congr 1; ext ⟨⟨a, F0⟩, ⟨a', F0'⟩⟩
    simp only [Finset.mem_biUnion, Finset.mem_filter, energyPairs, Finset.mem_product]; constructor
    · rintro ⟨y, _, ⟨⟨⟨ha, hF0⟩, ⟨ha', hF0'⟩⟩, h1, h2⟩⟩
      exact ⟨⟨⟨ha, hF0⟩, ⟨ha', hF0'⟩⟩, by
        simpa [mul_sub, mul_left_comm] using
          dvd_sub (dvd_mul_of_dvd_right h1 a') (dvd_mul_of_dvd_right h2 a)⟩
    · rintro ⟨⟨⟨ha, hF0⟩, ⟨ha', hF0'⟩⟩, hcol⟩
      obtain ⟨y, ⟨hy_mem, hy1⟩, _⟩ := huniq (a, F0) (Finset.mem_product.mpr ⟨ha, hF0⟩)
      exact ⟨y, hy_mem, ⟨⟨⟨ha, hF0⟩, ⟨ha', hF0'⟩⟩, hy1, (hA_copM a ha).symm.dvd_of_dvd_mul_left
        (by simpa [mul_sub, mul_left_comm] using dvd_sub (dvd_mul_of_dvd_right hy1 a') hcol)⟩⟩
  · intro y1 hy1 y2 hy2 hne
    change Disjoint _ _; rw [Finset.disjoint_left]; intro ⟨p1, p2⟩ h1 h2; simp only [Finset.mem_filter] at h1 h2
    obtain ⟨_, _, huniq_p⟩ := huniq p1 (Finset.mem_product.mp h1.1).1
    exact hne ((huniq_p y1 ⟨hy1, h1.2.1⟩).trans (huniq_p y2 ⟨hy2, h2.2.1⟩).symm)
lemma energyPairs_off_fiber_le {M Γ : F3Poly} {D m0 dA : ℕ} (hMm : M.Monic) (hMd : M.natDegree = D) (hsum : dA + m0 ≤ D)
    {a a' : F3Poly} (ha : a ∈ monicsFinset dA) (ha' : a' ∈ monicsFinset dA)
    (hcop : IsCoprime a a') :
    (((monicsFinset m0) ×ˢ (monicsFinset m0)).filter fun q =>
      M ∣ (a' * (q.1 + Γ) - a * (q.2 + Γ))).card ≤ 3 ^ (m0 - dA) := by
  let V := monicsFinset m0
  let S := (V ×ˢ V).filter fun q => M ∣ (a' * (q.1 + Γ) - a * (q.2 + Γ))
  change S.card ≤ 3 ^ (m0 - dA)
  by_cases hneS : S.Nonempty
  · obtain ⟨⟨G0, G0'⟩, hGmem⟩ := hneS
    have hG := Finset.mem_filter.mp hGmem; have hG0 : G0 ∈ V := (Finset.mem_product.mp hG.1).1
    have hG0' : G0' ∈ V := (Finset.mem_product.mp hG.1).2; rcases mem_monicsFinset.mp ha with ⟨ham, had⟩
    have hmon_mul : ∀ x ∈ monicsFinset dA, ∀ y ∈ V, x * y ∈ monicsFinset (dA + m0) :=
      fun x hx y hy => by
        rcases mem_monicsFinset.mp hx with ⟨hxm, hxd⟩; rcases mem_monicsFinset.mp hy with ⟨hym, hyd⟩
        exact mem_monicsFinset.mpr ⟨hxm.mul hym, by
          rw [Polynomial.natDegree_mul hxm.ne_zero hym.ne_zero, hxd, hyd]⟩
    have hsub : S ⊆ (polyDegLTFinset (m0 - dA)).image (fun Δ => (G0 + a * Δ, G0' + a' * Δ)) := by
      intro ⟨F0, F0'⟩ hFmem
      have hF := Finset.mem_filter.mp hFmem; have hF0 : F0 ∈ V := (Finset.mem_product.mp hF.1).1
      have hF0' : F0' ∈ V := (Finset.mem_product.mp hF.1).2
      have hdiff_dvd : M ∣ ((a' * F0 - a * F0') - (a' * G0 - a * G0')) := by
        rw [show (a' * F0 - a * F0') - (a' * G0 - a * G0') =
            (a' * (F0 + Γ) - a * (F0' + Γ)) - (a' * (G0 + Γ) - a * (G0' + Γ)) by ring]
        exact dvd_sub hF.2 hG.2
      have hlt_all : ((a' * F0 - a * F0') - (a' * G0 - a * G0')).degree <
          (M.natDegree : WithBot ℕ) := by
        rw [hMd]
        exact lt_of_lt_of_le (lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
          (max_lt (degree_sub_monics_lt (hmon_mul a' ha' F0 hF0) (hmon_mul a ha F0' hF0'))
            (degree_sub_monics_lt (hmon_mul a' ha' G0 hG0) (hmon_mul a ha G0' hG0'))))
          (WithBot.coe_le_coe.mpr hsum)
      have heq_lin : a' * (F0 - G0) = a * (F0' - G0') := by
        linear_combination sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt hMm hdiff_dvd hlt_all)
      rcases hcop.dvd_of_dvd_mul_left ⟨F0' - G0', heq_lin⟩ with ⟨Δ, hΔ⟩
      have hΔ' : F0' - G0' = a' * Δ := mul_left_cancel₀ ham.ne_zero (by rw [← heq_lin, hΔ]; ring)
      have hΔ_lt : Δ.degree < ((m0 - dA : ℕ) : WithBot ℕ) := by
        by_cases hΔ0 : Δ = 0
        · simp [hΔ0]
        · have hFG_lt := degree_sub_monics_lt hF0 hG0
          rw [hΔ, Polynomial.degree_eq_natDegree (mul_ne_zero ham.ne_zero hΔ0),
            Polynomial.natDegree_mul ham.ne_zero hΔ0, had] at hFG_lt
          have hnat : dA + Δ.natDegree < m0 := WithBot.coe_lt_coe.mp hFG_lt
          have hsub_lt : Δ.natDegree < m0 - dA := by omega
          rw [Polynomial.degree_eq_natDegree hΔ0]; exact WithBot.coe_lt_coe.mpr hsub_lt
      exact Finset.mem_image.mpr ⟨Δ, mem_polyDegLTFinset.mpr hΔ_lt, by ext <;> simp [← hΔ, ← hΔ']⟩
    exact le_trans (Finset.card_le_card hsub)
      (le_trans Finset.card_image_le (card_polyDegLTFinset (m0 - dA)).le)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hneS, Finset.card_empty]; exact Nat.zero_le _
/-- **Zero-Log-Loss Shifted-Interval Burgess Energy Bound (`E(Γ; A, H) ≤ 2 |A| H`)**. -/
theorem shifted_energy_le_twice {M Γ : F3Poly} {D m0 dA : ℕ}
    (hMm : M.Monic) (hMd : M.natDegree = D) (hdA : dA ≤ m0) (hsum : dA + m0 ≤ D)
    {A : Finset F3Poly} (hA_sub : A ⊆ monicsFinset dA)
    (hA_copM : ∀ a ∈ A, IsCoprime a M)
    (hA_cop : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → IsCoprime a a') :
    (energyPairs M Γ A (monicsFinset m0)).card ≤ 2 * A.card * (monicsFinset m0).card := by
  let V := monicsFinset m0; let E := energyPairs M Γ A V
  let Ediag := E.filter fun p => p.1.1 = p.2.1
  let Eoff := E.filter fun p => p.1.1 ≠ p.2.1
  have hsplit : E.card = Ediag.card + Eoff.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext p; simp only [Ediag, Eoff, Finset.mem_union, Finset.mem_filter]; tauto
    · exact Finset.disjoint_left.mpr fun p h1 h2 =>
        (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hdiag_le : Ediag.card ≤ A.card * V.card := by
    have hsub : Ediag ⊆ (A ×ˢ V).image (fun p => (p, p)) := by
      intro ⟨⟨a, F0⟩, ⟨a', F0'⟩⟩ hp
      simp only [Ediag, E, energyPairs, Finset.mem_filter, Finset.mem_product] at hp
      rcases hp with ⟨⟨⟨⟨ha, hF0⟩, ⟨_, hF0'⟩⟩, hcol⟩, rfl⟩
      have hMdiff : M ∣ (F0 - F0') := (hA_copM a ha).symm.dvd_of_dvd_mul_left
        (by simpa [mul_sub, mul_add, sub_sub_sub_cancel_right] using hcol)
      have hlt : (F0 - F0').degree < (M.natDegree : WithBot ℕ) := by
        rw [hMd]; exact lt_of_lt_of_le (degree_sub_monics_lt hF0 hF0')
          (WithBot.coe_le_coe.mpr (Nat.le_trans (Nat.le_add_left m0 dA) hsum))
      have heq : F0 = F0' := sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt hMm hMdiff hlt)
      subst heq; exact Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨ha, hF0⟩)
    exact le_trans (Finset.card_le_card hsub)
      (le_trans Finset.card_image_le (Finset.card_product A V).le)
  have hoff_le : Eoff.card ≤ A.card * A.card * 3 ^ (m0 - dA) := by
    let pairSet := (A ×ˢ A).filter fun p => p.1 ≠ p.2
    have hEq_biUnion : Eoff = pairSet.biUnion (fun p =>
        ((V ×ˢ V).filter fun q => M ∣ (p.2 * (q.1 + Γ) - p.1 * (q.2 + Γ))).image
          fun q => ((p.1, q.1), (p.2, q.2))) := by
      ext ⟨⟨a, F0⟩, ⟨a', F0'⟩⟩
      simp only [Eoff, E, energyPairs, pairSet, Finset.mem_biUnion, Finset.mem_image,
        Finset.mem_filter, Finset.mem_product]; constructor
      · rintro ⟨⟨⟨⟨ha, hF0⟩, ⟨ha', hF0'⟩⟩, hcol⟩, hne⟩
        exact ⟨(a, a'), ⟨⟨ha, ha'⟩, hne⟩, (F0, F0'), ⟨⟨hF0, hF0'⟩, hcol⟩, rfl⟩
      · rintro ⟨⟨a1, a2⟩, ⟨⟨ha1, ha2⟩, hne⟩, ⟨f1, f2⟩, ⟨⟨hf1, hf2⟩, hcol⟩, hmk⟩
        rcases Prod.mk.inj hmk with ⟨h1, h2⟩; rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact ⟨⟨⟨⟨ha1, hf1⟩, ⟨ha2, hf2⟩⟩, hcol⟩, hne⟩
    calc Eoff.card ≤ ∑ p ∈ pairSet,
            (((V ×ˢ V).filter fun q => M ∣ (p.2 * (q.1 + Γ) - p.1 * (q.2 + Γ))).image
              fun q => ((p.1, q.1), (p.2, q.2))).card := by
            rw [hEq_biUnion]; exact Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ pairSet, 3 ^ (m0 - dA) := Finset.sum_le_sum fun ⟨a, a'⟩ hp => by
            rcases Finset.mem_filter.mp hp with ⟨hprod, hne⟩; rcases Finset.mem_product.mp hprod with ⟨ha, ha'⟩
            exact le_trans Finset.card_image_le
              (energyPairs_off_fiber_le hMm hMd hsum (hA_sub ha) (hA_sub ha') (hA_cop a ha a' ha' hne))
      _ = pairSet.card * 3 ^ (m0 - dA) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (A ×ˢ A).card * 3 ^ (m0 - dA) := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
      _ = A.card * A.card * 3 ^ (m0 - dA) := by rw [Finset.card_product]
  have hoff_final : Eoff.card ≤ A.card * V.card := by
    have hA_card_le : A.card ≤ 3 ^ dA := by
      simpa [card_monicsFinset] using Finset.card_le_card hA_sub
    calc Eoff.card ≤ A.card * (A.card * 3 ^ (m0 - dA)) := by simpa [mul_assoc] using hoff_le
      _ ≤ A.card * (3 ^ dA * 3 ^ (m0 - dA)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hA_card_le)
      _ = A.card * V.card := by rw [← pow_add, Nat.add_sub_of_le hdA, card_monicsFinset]
  change E.card ≤ 2 * A.card * V.card; rw [hsplit, two_mul, add_mul]; exact Nat.add_le_add hdiag_le hoff_final
/-- Combined `∑_{y mod M} ν(y)^2 ≤ 2 |A| H` form of the zero-log-loss energy bound. -/
theorem sum_nuCount_sq_le_twice {M Γ : F3Poly} {D m0 dA : ℕ}
    (hMm : M.Monic) (hMd : M.natDegree = D) (hdA : dA ≤ m0) (hsum : dA + m0 ≤ D)
    {A : Finset F3Poly} (hA_sub : A ⊆ monicsFinset dA)
    (hA_copM : ∀ a ∈ A, IsCoprime a M)
    (hA_cop : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → IsCoprime a a') :
    ∑ y ∈ polyDegLTFinset D, (nuCount M Γ A (monicsFinset m0) y) ^ 2 ≤
      2 * A.card * (monicsFinset m0).card := by
  rw [sum_nuCount_sq_eq_energyPairs hMm hMd hA_copM]; exact shifted_energy_le_twice hMm hMd hdA hsum hA_sub hA_copM hA_cop
end ShiftedIntervalEnergy

/-! ## Section 2.3: Composite Moment `W_4 / W_6 / W_8` Euler Factors & `3^{-n/144}` Arithmetic -/
section CompositeMomentArithmetic
/-- Odd double factorial `(2r - 1)!!` counting perfect matchings on `Fin (2 * r)`. -/
def doubleFactorialOdd : ℕ → ℕ
  | 0 => 1
  | r + 1 => (2 * r + 1) * doubleFactorialOdd r
lemma doubleFactorialOdd_values : doubleFactorialOdd 1 = 1 ∧ doubleFactorialOdd 2 = 3 ∧
      doubleFactorialOdd 3 = 15 ∧ doubleFactorialOdd 4 = 105 := by decide
/-- Composite Euler-product domination: `∑_{T ⊆ S} (∏_T a_P)(∏_{S\T} b_P) = ∏_S (a_P + b_P) ≤ C^ω`. -/
theorem composite_euler_sum_le {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (a b : ι → ℝ) (C : ℝ) (hC0 : 0 ≤ C) (hnn : ∀ P ∈ S, 0 ≤ a P ∧ 0 ≤ b P)
    (hle : ∀ P ∈ S, a P + b P ≤ C) :
    ∑ T ∈ S.powerset, (∏ P ∈ T, a P) * (∏ P ∈ S \ T, b P) ≤ C ^ S.card := by
  rw [← Finset.prod_add]
  induction S using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx, pow_succ']
      have h1 : 0 ≤ a x + b x := add_nonneg (hnn x (Finset.mem_insert_self x s)).1
        (hnn x (Finset.mem_insert_self x s)).2
      have h2 : a x + b x ≤ C := hle x (Finset.mem_insert_self x s)
      have hprod_nn : 0 ≤ ∏ P ∈ s, (a P + b P) := Finset.prod_nonneg fun P hP =>
        add_nonneg (hnn P (Finset.mem_insert_of_mem hP)).1 (hnn P (Finset.mem_insert_of_mem hP)).2
      exact mul_le_mul h2 (ih (fun P hP => hnn P (Finset.mem_insert_of_mem hP))
        (fun P hP => hle P (Finset.mem_insert_of_mem hP))) hprod_nn hC0
/-- Local factor bounds underpinning `W_4` (`(34/9)^ω`), `W_6` (`16^ω`), `W_8` (`106^ω`). -/
theorem local_factor_W4_main (q : ℝ) (hq : 9 ≤ q) : (doubleFactorialOdd 2 : ℝ) + (2 * Real.sqrt q + 1) / q ≤ 34 / 9 := by
  have hq0 : 0 < q := by linarith
  have hlin : 18 * Real.sqrt q ≤ 7 * q - 9 := by
    have hsq_le : (18 * Real.sqrt q) ^ 2 ≤ (7 * q - 9) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hq0)]; nlinarith
    nlinarith [Real.sqrt_nonneg q]
  rw [show (doubleFactorialOdd 2 : ℝ) = 3 by norm_num [doubleFactorialOdd]]
  have hdiv : (2 * Real.sqrt q + 1) / q ≤ 7 / 9 := by
    rw [div_le_div_iff₀ hq0 (by norm_num : (0 : ℝ) < 9)]; linarith
  linarith
theorem local_factor_W4_W6_W8_integer : (doubleFactorialOdd 2 : ℚ) + 7 / 9 = 34 / 9 ∧ doubleFactorialOdd 3 + 1 = 16 ∧
      doubleFactorialOdd 4 + 1 = 106 := by norm_num [doubleFactorialOdd]
theorem local_factor_W4_W6_W8_sqrt_tail (q : ℝ) (hq : 27 ≤ q) :
    (3 : ℝ) / (q * Real.sqrt q) + (2 * Real.sqrt q + 1) / Real.sqrt q ≤ 3 ∧
      (15 : ℝ) / (q ^ 2 * Real.sqrt q) + (4 * Real.sqrt q + 1) / Real.sqrt q ≤ 5 ∧
      (105 : ℝ) / (q ^ 3 * Real.sqrt q) + (6 * Real.sqrt q + 2) / Real.sqrt q ≤ 7 := by
  have hq0 : 0 < q := by linarith
  have hsq0 : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hsq3 : 3 ≤ Real.sqrt q := by
    rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) from (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)).symm]
    exact Real.sqrt_le_sqrt (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (3 : ℝ) / (q * Real.sqrt q) ≤ 1 / 27 := by
      rw [div_le_div_iff₀ (mul_pos hq0 hsq0) (by norm_num : (0 : ℝ) < 27)]; nlinarith
    have h2 : (2 * Real.sqrt q + 1) / Real.sqrt q ≤ 7 / 3 := by
      rw [div_le_div_iff₀ hsq0 (by norm_num : (0 : ℝ) < 3)]; linarith
    linarith
  · have h1 : (15 : ℝ) / (q ^ 2 * Real.sqrt q) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (mul_pos (pow_pos hq0 2) hsq0) (by norm_num : (0 : ℝ) < 3)]
      have hq2 : (27 : ℝ) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by norm_num) hq 2; nlinarith
    have h2 : (4 * Real.sqrt q + 1) / Real.sqrt q ≤ 13 / 3 := by
      rw [div_le_div_iff₀ hsq0 (by norm_num : (0 : ℝ) < 3)]; linarith
    linarith
  · have h1 : (105 : ℝ) / (q ^ 3 * Real.sqrt q) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (mul_pos (pow_pos hq0 3) hsq0) (by norm_num : (0 : ℝ) < 3)]
      have hq3 : (27 : ℝ) ^ 3 ≤ q ^ 3 := pow_le_pow_left₀ (by norm_num) hq 3; nlinarith
    have h2 : (6 * Real.sqrt q + 2) / Real.sqrt q ≤ 20 / 3 := by
      rw [div_le_div_iff₀ hsq0 (by norm_num : (0 : ℝ) < 3)]; linarith
    linarith
/-- Critical Burgess threshold `α_crit(r) = (r + 1) / (4 r)`. -/
def burgessAlphaCrit (r : ℕ) : ℚ := ((r : ℚ) + 1) / (4 * (r : ℚ))
/-- Burgess power saving `δ(r, α) = (α - α_crit(r)) / r`. -/
def burgessSaving (r : ℕ) (α : ℚ) : ℚ := (α - burgessAlphaCrit r) / (r : ℚ)
/-- Exact zero-axiom Burgess dominance at `r = 4` (`5/16 < 1/3`, saving `1/192`) and
`r = 6` (`7/24 < 1/3`, optimal full-space saving `(1/3 - 7/24) / 6 = 1/144`). -/
theorem burgess_r4_r6_dominance : burgessAlphaCrit 2 = 3 / 8 ∧ burgessAlphaCrit 3 = 1 / 3 ∧
      burgessAlphaCrit 4 = 5 / 16 ∧ burgessAlphaCrit 4 < 1 / 3 ∧
      burgessSaving 4 (1 / 3) = 1 / 192 ∧
      burgessAlphaCrit 6 = 7 / 24 ∧ burgessAlphaCrit 6 < 1 / 3 ∧
      burgessSaving 6 (1 / 3) = 1 / 144 := by
  simp only [burgessSaving, burgessAlphaCrit]; norm_num
/-- **Global Optimality of `r = 6` (`3^{-n/144}`)**: for every `r ≥ 1`, `1/144 - δ(r, 1/3) = (r - 6)^2 / (144 r^2) ≥ 0`. -/
theorem burgessSaving_one_third_le_144 (r : ℕ) (hr : 1 ≤ r) : burgessSaving r (1 / 3) ≤ 1 / 144 := by
  have hrq : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr
  have hrne : (r : ℚ) ≠ 0 := ne_of_gt hrq
  have hdiff : (1 / 144 : ℚ) - burgessSaving r (1 / 3) =
      ((r : ℚ) - 6) ^ 2 / (144 * (r : ℚ) ^ 2) := by
    unfold burgessSaving burgessAlphaCrit; field_simp [hrne]; ring
  have hnonneg : (0 : ℚ) ≤ ((r : ℚ) - 6) ^ 2 / (144 * (r : ℚ) ^ 2) := div_nonneg (sq_nonneg _) (by positivity)
  linarith
/-- Skewed-box & short cube-ball exponent ladder for `r = 4` and `r = 6`. -/
theorem burgess_box_exponent_ladder : (3 * burgessAlphaCrit 4 = 15 / 16) ∧ (3 * burgessAlphaCrit 6 = 7 / 8) ∧
      (1 / 3 + 1 / (9 * burgessAlphaCrit 4) = 31 / 45) ∧
      (1 / 3 + 1 / (9 * burgessAlphaCrit 6) = 5 / 7) ∧
      (1 / 3 + 2 / (27 * burgessAlphaCrit 4) = 77 / 135) ∧
      (1 / 3 + 2 / (27 * burgessAlphaCrit 6) = 37 / 63) := by
  simp only [burgessAlphaCrit]; norm_num
end CompositeMomentArithmetic

/-! ## Section 3: Exact Reciprocal Twin-Goldbach Bijection & 3-Point Prime-Power Law -/
section ReciprocalTwinGoldbach
/-- Reciprocal polynomial `T^n F(1/T) = ∑_{i=0}^n F_{n-i} T^i` over `F_3[T]`. -/
def polyRev (n : ℕ) (F : F3Poly) : F3Poly := ∑ i ∈ Finset.range (n + 1), C (F.coeff (n - i)) * X ^ i
lemma coeff_polyRev (n : ℕ) (F : F3Poly) (i : ℕ) : (polyRev n F).coeff i = if i ≤ n then F.coeff (n - i) else 0 := by
  unfold polyRev; rw [coeff_finset_sum]; simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hi : i ≤ n
  · simp only [hi, ↓reduceIte]
    rw [Finset.sum_eq_single i (fun b _ hbi => by simp [show i ≠ b from hbi.symm])
      (fun h => absurd (Finset.mem_range.mpr (by omega)) h)]; simp
  · simp only [hi, ↓reduceIte]
    exact Finset.sum_eq_zero fun b hb => by
      have := Finset.mem_range.mp hb; simp [show i ≠ b by omega]
lemma polyRev_polyRev {n : ℕ} {F : F3Poly} (hF : F.natDegree ≤ n) : polyRev n (polyRev n F) = F := by
  ext i; rw [coeff_polyRev]
  by_cases hi : i ≤ n
  · simp only [hi, ↓reduceIte, coeff_polyRev, show n - i ≤ n by omega, show n - (n - i) = i by omega]
  · simp only [hi, ↓reduceIte]; exact (coeff_eq_zero_of_natDegree_le hF (by omega)).symm
lemma natDegree_polyRev {n : ℕ} {F : F3Poly} (h0 : F.coeff 0 ≠ 0) : (polyRev n F).natDegree = n :=
  le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
      rw [coeff_polyRev]; simp [show ¬(k ≤ n) by omega])
    (le_natDegree_of_ne_zero (by rw [coeff_polyRev]; simpa))
lemma leadingCoeff_polyRev {n : ℕ} {F : F3Poly} (h0 : F.coeff 0 ≠ 0) : (polyRev n F).leadingCoeff = F.coeff 0 := by
  rw [leadingCoeff, natDegree_polyRev h0, coeff_polyRev]; simp
lemma polyRev_monic_deg {n : ℕ} {F : F3Poly} (h0 : F.coeff 0 = 1) : (polyRev n F).Monic ∧ (polyRev n F).natDegree = n := by
  have hne : F.coeff 0 ≠ 0 := by rw [h0]; decide
  exact ⟨by rw [Monic, leadingCoeff_polyRev hne, h0], natDegree_polyRev hne⟩
lemma polyRev_mul {a b : ℕ} {A B : F3Poly} (hA : A.natDegree ≤ a) (hB : B.natDegree ≤ b) :
    polyRev (a + b) (A * B) = polyRev a A * polyRev b B := by
  ext k; rw [coeff_polyRev, Polynomial.coeff_mul]
  by_cases hk : k ≤ a + b
  · simp only [hk, ↓reduceIte, Polynomial.coeff_mul]
    let S1 := (Finset.antidiagonal (a + b - k)).filter fun p => p.1 ≤ a ∧ p.2 ≤ b
    let S2 := (Finset.antidiagonal k).filter fun p => p.1 ≤ a ∧ p.2 ≤ b
    have hL : ∑ p ∈ Finset.antidiagonal (a + b - k), A.coeff p.1 * B.coeff p.2 = ∑ p ∈ S1, A.coeff p.1 * B.coeff p.2 :=
      (Finset.sum_subset (Finset.filter_subset _ _) fun p hp hpnot => by
        by_cases ha : p.1 ≤ a
        · have hb : b < p.2 := by
            by_contra hle; exact hpnot (Finset.mem_filter.mpr ⟨hp, ha, not_lt.mp hle⟩)
          rw [coeff_eq_zero_of_natDegree_le hB hb, mul_zero]
        · rw [coeff_eq_zero_of_natDegree_le hA (not_le.mp ha), zero_mul]).symm
    have hR : ∑ p ∈ Finset.antidiagonal k, (polyRev a A).coeff p.1 * (polyRev b B).coeff p.2 =
        ∑ p ∈ S2, (polyRev a A).coeff p.1 * (polyRev b B).coeff p.2 :=
      (Finset.sum_subset (Finset.filter_subset _ _) fun p hp hpnot => by
        by_cases ha : p.1 ≤ a
        · have hb : ¬(p.2 ≤ b) := fun h => hpnot (Finset.mem_filter.mpr ⟨hp, ha, h⟩)
          rw [coeff_polyRev b B p.2]; simp [hb]
        · rw [coeff_polyRev a A p.1]; simp [ha]).symm
    rw [hL, hR]
    refine Finset.sum_nbij (fun p => (a - p.1, b - p.2)) ?_ ?_ ?_ ?_
    · intro p hp; rcases Finset.mem_filter.mp hp with ⟨hant, ha, hb⟩
      have := Finset.mem_antidiagonal.mp hant
      exact Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by omega), by omega, by omega⟩
    · intro p1 hp1 p2 hp2 heq
      rcases Finset.mem_filter.mp hp1 with ⟨_, ha1, hb1⟩; rcases Finset.mem_filter.mp hp2 with ⟨_, ha2, hb2⟩
      rcases Prod.mk.inj heq with ⟨h1, h2⟩; ext <;> omega
    · intro q hq; rcases Finset.mem_filter.mp hq with ⟨hant, ha, hb⟩
      have := Finset.mem_antidiagonal.mp hant
      exact ⟨(a - q.1, b - q.2), Finset.mem_filter.mpr
        ⟨Finset.mem_antidiagonal.mpr (by omega), by omega, by omega⟩, by ext <;> dsimp <;> omega⟩
    · intro p hp; rcases Finset.mem_filter.mp hp with ⟨_, ha, hb⟩
      simp only [coeff_polyRev, show a - p.1 ≤ a by omega, show b - p.2 ≤ b by omega, ↓reduceIte,
        show a - (a - p.1) = p.1 by omega, show b - (b - p.2) = p.2 by omega]
  · simp only [hk, ↓reduceIte, Polynomial.coeff_mul]
    exact (Finset.sum_eq_zero fun p hp => by
      have := Finset.mem_antidiagonal.mp hp
      by_cases ha : p.1 ≤ a
      · rw [coeff_polyRev b B p.2]; simp [show ¬(p.2 ≤ b) by omega]
      · rw [coeff_polyRev a A p.1]; simp [ha]).symm
lemma irreducible_polyRev_of_irreducible {n : ℕ} {F : F3Poly}
    (hdeg : F.natDegree = n) (h0 : F.coeff 0 ≠ 0) (hF : Irreducible F) :
    Irreducible (polyRev n F) := by
  have hFne : F ≠ 0 := hF.ne_zero
  have hn_pos : 1 ≤ n := by
    by_contra hle; have hz : F.natDegree = 0 := by omega
    exact hF.not_isUnit (by
      rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hFne, hz]; rfl)
  have hrev_deg : (polyRev n F).natDegree = n := natDegree_polyRev h0
  have hrev_ne : polyRev n F ≠ 0 := fun hz => by rw [hz, natDegree_zero] at hrev_deg; omega
  have hrev_nu : ¬ IsUnit (polyRev n F) := fun hu => by
    have hd0 := Polynomial.isUnit_iff_degree_eq_zero.mp hu; rw [Polynomial.degree_eq_natDegree hrev_ne, hrev_deg] at hd0
    have : n = 0 := WithBot.coe_inj.mp hd0; omega
  refine ⟨hrev_nu, fun A B hAB => ?_⟩
  have hA0 : A ≠ 0 := fun h => hrev_ne (by rw [hAB, h, zero_mul])
  have hB0 : B ≠ 0 := fun h => hrev_ne (by rw [hAB, h, mul_zero])
  have hsum : A.natDegree + B.natDegree = n := by
    rw [← Polynomial.natDegree_mul hA0 hB0, ← hAB, hrev_deg]
  have hAB0 : A.coeff 0 * B.coeff 0 ≠ 0 := by
    have hcoeff0 : (polyRev n F).coeff 0 = F.coeff n := by rw [coeff_polyRev]; simp
    have hFn : F.coeff n ≠ 0 := by rw [← hdeg]; exact Polynomial.leadingCoeff_ne_zero.mpr hFne
    rw [← Polynomial.mul_coeff_zero, ← hAB, hcoeff0]; exact hFn
  have hAc0 : A.coeff 0 ≠ 0 := left_ne_zero_of_mul hAB0; have hBc0 : B.coeff 0 ≠ 0 := right_ne_zero_of_mul hAB0
  have hF_fac : F = polyRev A.natDegree A * polyRev B.natDegree B := by
    rw [← polyRev_mul le_rfl le_rfl, hsum, ← hAB, polyRev_polyRev hdeg.le]
  rcases hF.isUnit_or_isUnit hF_fac with huA | huB
  · left
    have hneA : polyRev A.natDegree A ≠ 0 := fun hz => hAc0 (by
      have := congr_arg (fun p : F3Poly => p.coeff A.natDegree) hz
      rw [coeff_polyRev] at this; simpa using this)
    have hdegA : A.natDegree = 0 := by
      have hd := Polynomial.isUnit_iff_degree_eq_zero.mp huA
      rw [Polynomial.degree_eq_natDegree hneA, natDegree_polyRev hAc0] at hd; exact WithBot.coe_inj.mp hd
    rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hA0, hdegA]; rfl
  · right
    have hneB : polyRev B.natDegree B ≠ 0 := fun hz => hBc0 (by
      have := congr_arg (fun p : F3Poly => p.coeff B.natDegree) hz
      rw [coeff_polyRev] at this; simpa using this)
    have hdegB : B.natDegree = 0 := by
      have hd := Polynomial.isUnit_iff_degree_eq_zero.mp huB
      rw [Polynomial.degree_eq_natDegree hneB, natDegree_polyRev hBc0] at hd; exact WithBot.coe_inj.mp hd
    rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hB0, hdegB]; rfl
/-- Reciprocal involution preserves irreducibility for all `F` with `deg F = n` and `F(0) ≠ 0`. -/
theorem irreducible_polyRev_iff {n : ℕ} {F : F3Poly} (hdeg : F.natDegree = n) (h0 : F.coeff 0 ≠ 0) :
    Irreducible (polyRev n F) ↔ Irreducible F := by
  refine ⟨fun hrev => ?_, irreducible_polyRev_of_irreducible hdeg h0⟩
  have hrev_c0 : (polyRev n F).coeff 0 ≠ 0 := by
    rw [coeff_polyRev]; simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, ← hdeg]
    exact Polynomial.leadingCoeff_ne_zero.mpr (fun hz => h0 (by simp [hz]))
  have := irreducible_polyRev_of_irreducible (natDegree_polyRev h0) hrev_c0 hrev
  rwa [polyRev_polyRev hdeg.le] at this
lemma irreducible_neg_iff_F3 (p : F3Poly) : Irreducible (-p) ↔ Irreducible p :=
  (Associated.irreducible_iff (⟨(-1 : F3Polyˣ), by simp⟩ : Associated p (-p))).symm
lemma coeff_one_zero_F3 : (1 : F3Poly).coeff 0 = 1 := by
  rw [← Polynomial.C_1, Polynomial.coeff_C]; simp
lemma polyRev_two_X_pow_sub {n : ℕ} (F : F3Poly) : polyRev n (2 * X ^ n - F) = 2 - polyRev n F := by
  ext i; rw [coeff_polyRev, Polynomial.coeff_sub (2 : F3Poly), coeff_polyRev]
  by_cases hi : i ≤ n
  · simp only [hi, ↓reduceIte, coeff_sub]
    have h1 : (2 * X ^ n : F3Poly).coeff (n - i) = (2 : F3Poly).coeff i := by
      rw [← Polynomial.C_ofNat, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      by_cases hi0 : i = 0
      · subst hi0; simp
      · simp [show n - i ≠ n by omega, hi0]
    rw [h1]
  · simp only [hi, ↓reduceIte, sub_zero]
    rw [← Polynomial.C_ofNat, Polynomial.coeff_C, ite_eq_right_iff.mpr (by omega)]
lemma two_X_pow_sub_monic_deg {n : ℕ} {F : F3Poly} (hFm : F.Monic) (hFd : F.natDegree = n) :
    (2 * X ^ n - F).Monic ∧ (2 * X ^ n - F).natDegree = n := by
  apply monic_and_natDegree_of_coeff
  · rw [coeff_sub, ← Polynomial.C_ofNat, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp only [↓reduceIte, mul_one]; rw [← hFd, hFm.coeff_natDegree]; decide
  · intro k hk
    rw [coeff_sub, ← Polynomial.C_ofNat, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr (by omega), mul_zero, coeff_eq_zero_of_natDegree_le hFd.le hk, sub_self]
lemma coeff_zero_ne_zero_of_irreducible_deg_ge_two {F : F3Poly}
    (hdeg : 2 ≤ F.natDegree) (hF : Irreducible F) : F.coeff 0 ≠ 0 := by
  intro hc0
  rcases Polynomial.X_dvd_iff.mpr hc0 with ⟨q, hq⟩
  rcases hF.isUnit_or_isUnit hq with hXu | hqu
  · exact irreducible_X.not_isUnit hXu
  · have hqdeg : q.natDegree = 0 := by
      have hd := Polynomial.isUnit_iff_degree_eq_zero.mp hqu
      rw [Polynomial.degree_eq_natDegree hqu.ne_zero] at hd; exact WithBot.coe_inj.mp hd
    have : F.natDegree = 1 := by
      rw [hq, Polynomial.natDegree_mul (X_ne_zero (R := ZMod 3)) hqu.ne_zero, natDegree_X, hqdeg]
    omega
/-- Monic binary Goldbach pairs `(F, 2 T^n - F)` of degree `n`. -/
def goldbachPairs_2Xn (n : ℕ) : Finset F3Poly := (monicsFinset n).filter fun F => Irreducible F ∧ Irreducible (2 * X ^ n - F)
/-- Monic twin prime pairs `(H, H + 1)` of degree `n`. -/
def twinPairs (n : ℕ) : Finset F3Poly := (monicsFinset n).filter fun H => Irreducible H ∧ Irreducible (H + 1)
/-- Count of monic binary Goldbach representations `F + (2 T^n - F) = 2 T^n` of degree `n`. -/
def goldbachCount_2Xn (n : ℕ) : ℕ := (goldbachPairs_2Xn n).card
/-- Count of monic twin prime pairs `(H, H + 1)` of degree `n`. -/
def twinCount (n : ℕ) : ℕ := (twinPairs n).card
lemma twinPairs_coeff_zero_eq_one {n : ℕ} (hn : 2 ≤ n) {H : F3Poly} (hH : H ∈ twinPairs n) : H.coeff 0 = 1 := by
  rcases Finset.mem_filter.mp hH with ⟨hHm, hHirr, hH1irr⟩; rcases mem_monicsFinset.mp hHm with ⟨_, hdeg⟩
  have h0ne : H.coeff 0 ≠ 0 := coeff_zero_ne_zero_of_irreducible_deg_ge_two (by omega) hHirr
  have h1deg : (H + 1).natDegree = n := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_one]; omega), hdeg]
  have h1ne : (H + 1).coeff 0 ≠ 0 := coeff_zero_ne_zero_of_irreducible_deg_ge_two (by omega) hH1irr
  rw [coeff_add, coeff_one_zero_F3] at h1ne
  rcases zmod3_cases (H.coeff 0) with h | h | h
  · exact absurd h h0ne
  · exact h
  · exfalso; apply h1ne; rw [h]; decide
lemma card_goldbach_coeff0_one_eq_twin {n : ℕ} (hn : 2 ≤ n) :
    ((goldbachPairs_2Xn n).filter fun F => F.coeff 0 = 1).card = (twinPairs n).card := by
  refine Finset.card_bij (fun F _ => polyRev n F) ?_ ?_ ?_
  · intro F hF
    rcases Finset.mem_filter.mp hF with ⟨hGB, hc0⟩; rcases Finset.mem_filter.mp hGB with ⟨hFm, hFirr, hGirr⟩
    rcases mem_monicsFinset.mp hFm with ⟨hmon, hdeg⟩
    have hc0_ne : F.coeff 0 ≠ 0 := by rw [hc0]; decide
    have hGmon := two_X_pow_sub_monic_deg hmon hdeg
    have hGc0_ne : (2 * X ^ n - F).coeff 0 ≠ 0 := by
      rw [coeff_sub, ← Polynomial.C_ofNat, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr (by omega), mul_zero, hc0]; decide
    have hrevF_irr : Irreducible (polyRev n F) := (irreducible_polyRev_iff hdeg hc0_ne).mpr hFirr
    have hrevG_irr : Irreducible (polyRev n (2 * X ^ n - F)) := (irreducible_polyRev_iff hGmon.2 hGc0_ne).mpr hGirr
    have hneg_eq : polyRev n (2 * X ^ n - F) = -(polyRev n F + 1) := by
      rw [polyRev_two_X_pow_sub, poly_two_eq_neg_one]; ring
    rw [hneg_eq, irreducible_neg_iff_F3] at hrevG_irr
    exact Finset.mem_filter.mpr ⟨mem_monicsFinset.mpr (polyRev_monic_deg hc0), hrevF_irr, hrevG_irr⟩
  · intro F1 hF1 F2 hF2 heq
    have hd1 := (mem_monicsFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hF1).1).1).2
    have hd2 := (mem_monicsFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hF2).1).1).2
    rw [← polyRev_polyRev hd1.le, ← polyRev_polyRev hd2.le, heq]
  · intro H hH
    have hHc0 : H.coeff 0 = 1 := twinPairs_coeff_zero_eq_one hn hH; rcases Finset.mem_filter.mp hH with ⟨hHm, hHirr, hH1irr⟩
    rcases mem_monicsFinset.mp hHm with ⟨hmon, hdeg⟩
    have hHc0_ne : H.coeff 0 ≠ 0 := by rw [hHc0]; decide
    have hrevH := polyRev_monic_deg (n := n) hHc0
    have hFirr : Irreducible (polyRev n H) := (irreducible_polyRev_iff hdeg hHc0_ne).mpr hHirr
    have hH1deg : (H + 1).natDegree = n := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_one]; omega), hdeg]
    have hH1c0 : (H + 1).coeff 0 ≠ 0 := by rw [coeff_add, coeff_one_zero_F3, hHc0]; decide
    have hrevH1_irr : Irreducible (polyRev n (H + 1)) := (irreducible_polyRev_iff hH1deg hH1c0).mpr hH1irr
    have hG_eq : 2 * X ^ n - polyRev n H = -(polyRev n (H + 1)) := by
      have h1 := polyRev_two_X_pow_sub (n := n) (polyRev n H); rw [polyRev_polyRev hdeg.le] at h1
      have h2 : polyRev n (2 * X ^ n - polyRev n H) = -(H + 1) := by
        rw [h1, poly_two_eq_neg_one]; ring
      rw [← polyRev_polyRev (two_X_pow_sub_monic_deg hrevH.1 hrevH.2).2.le, h2]
      ext i; rw [coeff_polyRev, Polynomial.coeff_neg (polyRev n (H + 1)), coeff_polyRev,
        Polynomial.coeff_neg]
      by_cases hi : i ≤ n <;> simp [hi]
    have hGirr : Irreducible (2 * X ^ n - polyRev n H) := by
      rw [hG_eq, irreducible_neg_iff_F3]; exact hrevH1_irr
    have hFc0 : (polyRev n H).coeff 0 = 1 := by
      rw [coeff_polyRev]; simp [← hdeg, hmon.coeff_natDegree]
    exact ⟨polyRev n H, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨mem_monicsFinset.mpr hrevH, hFirr, hGirr⟩, hFc0⟩,
      polyRev_polyRev hdeg.le⟩
/-- **Exact Reciprocal Twin-Goldbach Bijection (`goldbachCount_2Xn n = 2 * twinCount n`)**:
For every `n ≥ 2`, `π_GB(n; 2 T^n) = 2 * π_twin(n)` identically! -/
theorem twin_goldbach_bijection {n : ℕ} (hn : 2 ≤ n) : goldbachCount_2Xn n = 2 * twinCount n := by
  let GB1 := (goldbachPairs_2Xn n).filter fun F => F.coeff 0 = 1
  let GB2 := (goldbachPairs_2Xn n).filter fun F => F.coeff 0 = 2
  have hsplit : (goldbachPairs_2Xn n).card = GB1.card + GB2.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext F; simp only [GB1, GB2, Finset.mem_union, Finset.mem_filter]; constructor
      · intro hF
        rcases Finset.mem_filter.mp hF with ⟨hFm, hFirr, _⟩; have hdeg := (mem_monicsFinset.mp hFm).2
        have hc0 : F.coeff 0 ≠ 0 := coeff_zero_ne_zero_of_irreducible_deg_ge_two (by omega) hFirr
        rcases zmod3_cases (F.coeff 0) with h | h | h
        · exact absurd h hc0
        · exact Or.inl ⟨hF, h⟩
        · exact Or.inr ⟨hF, h⟩
      · rintro (⟨hF, _⟩ | ⟨hF, _⟩) <;> exact hF
    · exact Finset.disjoint_left.mpr fun F h1 h2 => by
        have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
        rw [e1] at e2; exact absurd e2 (by decide)
  have hGB1_eq_GB2 : GB1.card = GB2.card := by
    refine Finset.card_bij (fun F _ => 2 * X ^ n - F) ?_ (fun _ _ _ _ h => by linear_combination -h) ?_
    · intro F hF
      rcases Finset.mem_filter.mp hF with ⟨hGB, hc0⟩; rcases Finset.mem_filter.mp hGB with ⟨hFm, hFirr, hGirr⟩
      rcases mem_monicsFinset.mp hFm with ⟨hmon, hdeg⟩
      have hinv : 2 * X ^ n - (2 * X ^ n - F) = F := by ring
      have hGc0 : (2 * X ^ n - F).coeff 0 = 2 := by
        rw [coeff_sub, ← Polynomial.C_ofNat, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ite_eq_right_iff.mpr (by omega), mul_zero, hc0]; decide
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨mem_monicsFinset.mpr (two_X_pow_sub_monic_deg hmon hdeg), hGirr, by rwa [hinv]⟩, hGc0⟩
    · intro G hG
      rcases Finset.mem_filter.mp hG with ⟨hGB, hc0⟩; rcases Finset.mem_filter.mp hGB with ⟨hGm, hGirr, hFirr⟩
      rcases mem_monicsFinset.mp hGm with ⟨hmon, hdeg⟩
      have hinv : 2 * X ^ n - (2 * X ^ n - G) = G := by ring
      have hFc0 : (2 * X ^ n - G).coeff 0 = 1 := by
        rw [coeff_sub, ← Polynomial.C_ofNat, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ite_eq_right_iff.mpr (by omega), mul_zero, hc0]; decide
      exact ⟨2 * X ^ n - G, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨mem_monicsFinset.mpr (two_X_pow_sub_monic_deg hmon hdeg), hFirr, by rwa [hinv]⟩, hFc0⟩, hinv⟩
  have h1 : GB1.card = (twinPairs n).card := card_goldbach_coeff0_one_eq_twin hn; unfold goldbachCount_2Xn twinCount; omega
/-- Every polynomial `F ∈ F_3[T]` satisfies `X ∣ F * (F + 1) * (F + 2)`. -/
theorem X_dvd_triple_prod (F : F3Poly) : X ∣ F * (F + 1) * (F + 2) := by
  rw [Polynomial.X_dvd_iff]
  simp only [Polynomial.mul_coeff_zero, coeff_add, coeff_one_zero_F3,
    show (2 : F3Poly).coeff 0 = 2 by rw [← Polynomial.C_ofNat, Polynomial.coeff_C]; simp]
  rcases zmod3_cases (F.coeff 0) with h | h | h <;> rw [h] <;> decide
/-- **3-Point `(0, 1, 2)` Prime-Triple Vanishing**: for every `F ∈ F_3[T]` with `deg F ≥ 2`,
`X ∣ F * (F + 1) * (F + 2)` forces at least one of `F, F + 1, F + 2` to be reducible. -/
theorem no_prime_triple_deg_ge_two {F : F3Poly} (hdeg : 2 ≤ F.natDegree) :
    ¬(Irreducible F ∧ Irreducible (F + 1) ∧ Irreducible (F + 2)) := by
  rintro ⟨h0, h1, h2⟩
  have h1deg : 2 ≤ (F + 1).natDegree := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_one]; omega)]; exact hdeg
  have h2deg : 2 ≤ (F + 2).natDegree := by
    have h2lt : (2 : F3Poly).natDegree < F.natDegree := by
      rw [← Polynomial.C_ofNat, natDegree_C]; omega
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h2lt]; exact hdeg
  rcases irreducible_X.prime.dvd_or_dvd (X_dvd_triple_prod F) with h01 | hX2
  · rcases irreducible_X.prime.dvd_or_dvd h01 with hX0 | hX1
    · exact coeff_zero_ne_zero_of_irreducible_deg_ge_two hdeg h0 (Polynomial.X_dvd_iff.mp hX0)
    · exact coeff_zero_ne_zero_of_irreducible_deg_ge_two h1deg h1 (Polynomial.X_dvd_iff.mp hX1)
  · exact coeff_zero_ne_zero_of_irreducible_deg_ge_two h2deg h2 (Polynomial.X_dvd_iff.mp hX2)
/-- Exact Frobenius prime-power witness for `n = 3^k`: `(T + 1)^{3^k} = T^{3^k} + 1` and `(T + 2)^{3^k} = T^{3^k} + 2`. -/
theorem frobenius_prime_power_triple_witness (k : ℕ) : (X + 1 : F3Poly) ^ (3 ^ k) = X ^ (3 ^ k) + 1 ∧
      (X + 2 : F3Poly) ^ (3 ^ k) = X ^ (3 ^ k) + 2 := by
  have hgen : ∀ (c : ZMod 3), (X + C c : F3Poly) ^ (3 ^ k) = X ^ (3 ^ k) + C c := fun c => by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, pow_mul, ih, poly_add_cube, ← pow_mul, ← pow_succ, ← map_pow, zmod3_cube]
  exact ⟨by simpa using hgen 1, by simpa [Polynomial.C_ofNat] using hgen 2⟩
end ReciprocalTwinGoldbach
end
end Char3Chowla.AllMod3Lagrange
