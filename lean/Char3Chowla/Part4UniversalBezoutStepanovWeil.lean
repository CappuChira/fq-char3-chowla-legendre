import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
/-!
# Repo D Sprint 4: Universal Odd-Characteristic Zero-Geometry Bezout-Stepanov Hyperelliptic Weil Bound
Standalone Lean 4.36 formalization of the universal odd-characteristic (`(2 : K) ≠ 0`)
zero-geometry Bezout-Hasse-Schmidt Stepanov proof of the hyperelliptic Weil bound across
ALL odd-characteristic finite fields (`F_3, F_5, F_7, F_{11}, ..., F_{p^d}`) and ALL genera
`g ≥ 1` (`deg h = 2 * g + 1`), together with the general even-degree Mobius bridge (`2*g + 2 → 2*g + 1`):
1. `HypRing K h` and generalized conjugate norm degree parity `natDegree_normPoly_eq_wdeg`;
2. Denominator-free Bezout-Hasse-Schmidt flow `(fgX, fgY)` with zero division by `p`,
   `fgY_sq_eq_eval_fgX`, `wdeg_Delta_le`, and general-prime Frobenius annihilation `Delta_mul_frob`;
3. Weierstrass semigroup `W = ⟨2, 2g + 1⟩`, exact general-genus triangle counting
   (`card_varIdx_eq_card_eqIdx_add_one`), and nonzero auxiliary polynomial `exists_nonzero_aux_poly`;
4. Conjugate norm divisibility (`dvd_normPoly_of_y_ne_zero`, `dvd_normPoly_of_y_eq_zero`),
   quadratic twist (`bezout_stepanov_abs`), `universal_hyperelliptic_weil_bound`, and
   `even_degree_mobius_bridge`.
Zero algebraic geometry, zero schemes, zero divisors, zero Riemann-Roch, zero etale cohomology,
zero formal group, and zero division by the characteristic `p`.
-/
open scoped BigOperators Polynomial Classical
open Polynomial
namespace Char3Chowla.UniversalWeil
noncomputable section

/-! ## Section 1: `HypRing K h` & Generalized Norm Degree Parity -/
/-- The quadratic extension ring `K[X, Y] / (Y^2 - h(X))` represented as explicit pairs `(A, B)`. -/
@[ext]
structure HypRing (K : Type*) [CommRing K] (h : K[X]) where
  A : K[X]
  B : K[X]
section HypRingAlgebra
variable {K : Type*} [CommRing K] {h : K[X]}
scoped instance hypRingZero : Zero (HypRing K h) := ⟨⟨0, 0⟩⟩
scoped instance hypRingOne : One (HypRing K h) := ⟨⟨1, 0⟩⟩
scoped instance hypRingAdd : Add (HypRing K h) := ⟨fun u v => ⟨u.A + v.A, u.B + v.B⟩⟩
scoped instance hypRingNeg : Neg (HypRing K h) := ⟨fun u => ⟨-u.A, -u.B⟩⟩
scoped instance hypRingSub : Sub (HypRing K h) := ⟨fun u v => ⟨u.A - v.A, u.B - v.B⟩⟩
scoped instance hypRingMul : Mul (HypRing K h) := ⟨fun u v => ⟨u.A * v.A + u.B * v.B * h, u.A * v.B + u.B * v.A⟩⟩
scoped instance hypRingNSMul : SMul ℕ (HypRing K h) := ⟨fun n u => ⟨n • u.A, n • u.B⟩⟩
scoped instance hypRingZSMul : SMul ℤ (HypRing K h) := ⟨fun n u => ⟨n • u.A, n • u.B⟩⟩
@[simp] lemma zero_A : (0 : HypRing K h).A = 0 := rfl
@[simp] lemma zero_B : (0 : HypRing K h).B = 0 := rfl
@[simp] lemma one_A : (1 : HypRing K h).A = 1 := rfl
@[simp] lemma one_B : (1 : HypRing K h).B = 0 := rfl
@[simp] lemma add_A (u v : HypRing K h) : (u + v).A = u.A + v.A := rfl
@[simp] lemma add_B (u v : HypRing K h) : (u + v).B = u.B + v.B := rfl
@[simp] lemma neg_A (u : HypRing K h) : (-u).A = -u.A := rfl
@[simp] lemma neg_B (u : HypRing K h) : (-u).B = -u.B := rfl
@[simp] lemma sub_A (u v : HypRing K h) : (u - v).A = u.A - v.A := rfl
@[simp] lemma sub_B (u v : HypRing K h) : (u - v).B = u.B - v.B := rfl
@[simp] lemma mul_A (u v : HypRing K h) : (u * v).A = u.A * v.A + u.B * v.B * h := rfl
@[simp] lemma mul_B (u v : HypRing K h) : (u * v).B = u.A * v.B + u.B * v.A := rfl
@[simp] lemma nsmul_A (n : ℕ) (u : HypRing K h) : (n • u).A = n • u.A := rfl
@[simp] lemma nsmul_B (n : ℕ) (u : HypRing K h) : (n • u).B = n • u.B := rfl
@[simp] lemma zsmul_A (n : ℤ) (u : HypRing K h) : (n • u).A = n • u.A := rfl
@[simp] lemma zsmul_B (n : ℤ) (u : HypRing K h) : (n • u).B = n • u.B := rfl
scoped instance hypRingCommRing : CommRing (HypRing K h) where
  add_assoc a b c := by apply HypRing.ext <;> simp [add_assoc]
  zero_add a := by apply HypRing.ext <;> simp
  add_zero a := by apply HypRing.ext <;> simp
  nsmul := (· • ·)
  nsmul_zero a := by apply HypRing.ext <;> simp
  nsmul_succ n a := by apply HypRing.ext <;> simp <;> ring
  zsmul := (· • ·)
  zsmul_zero' a := by apply HypRing.ext <;> simp
  zsmul_succ' n a := by apply HypRing.ext <;> simp [Nat.succ_eq_add_one, add_smul]
  zsmul_neg' n a := by apply HypRing.ext <;> simp [Nat.succ_eq_add_one] <;> ring
  add_comm a b := by apply HypRing.ext <;> simp [add_comm]
  neg_add_cancel a := by apply HypRing.ext <;> simp
  sub_eq_add_neg a b := by apply HypRing.ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by apply HypRing.ext <;> simp <;> ring
  one_mul a := by apply HypRing.ext <;> simp
  mul_one a := by apply HypRing.ext <;> simp
  left_distrib a b c := by apply HypRing.ext <;> simp <;> ring
  right_distrib a b c := by apply HypRing.ext <;> simp <;> ring
  zero_mul a := by apply HypRing.ext <;> simp
  mul_zero a := by apply HypRing.ext <;> simp
  mul_comm a b := by apply HypRing.ext <;> simp <;> ring
def ofPoly (p : K[X]) : HypRing K h := ⟨p, 0⟩
def ofPolyHom : K[X] →+* HypRing K h where
  toFun := ofPoly
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := by apply HypRing.ext <;> simp [ofPoly]
  map_add' _ _ := by apply HypRing.ext <;> simp [ofPoly]
@[simp] lemma ofPoly_A (p : K[X]) : (ofPoly (h := h) p).A = p := rfl
@[simp] lemma ofPoly_B (p : K[X]) : (ofPoly (h := h) p).B = 0 := rfl
@[simp] lemma ofPolyHom_apply (p : K[X]) : ofPolyHom (h := h) p = ofPoly p := rfl
scoped instance hypRingSMul : SMul K (HypRing K h) := ⟨fun c u => ⟨Polynomial.C c * u.A, Polynomial.C c * u.B⟩⟩
@[simp] lemma smul_A (c : K) (u : HypRing K h) : (c • u).A = Polynomial.C c * u.A := rfl
@[simp] lemma smul_B (c : K) (u : HypRing K h) : (c • u).B = Polynomial.C c * u.B := rfl
scoped instance hypRingAlgebra : Algebra K (HypRing K h) where
  algebraMap := ofPolyHom.comp Polynomial.C
  smul := (· • ·)
  commutes' _ _ := by apply HypRing.ext <;> simp <;> ring
  smul_def' _ _ := by apply HypRing.ext <;> simp
@[simp] lemma algebraMap_A (c : K) : (algebraMap K (HypRing K h) c).A = Polynomial.C c := rfl
@[simp] lemma algebraMap_B (c : K) : (algebraMap K (HypRing K h) c).B = 0 := rfl
lemma algebraMap_injective : Function.Injective (algebraMap K (HypRing K h)) := fun _ _ hEq => C_injective (congrArg HypRing.A hEq)
scoped instance hypRingCharP {p : ℕ} [CharP K p] : CharP (HypRing K h) p := charP_of_injective_algebraMap algebraMap_injective p
def varX : HypRing K h := ⟨Polynomial.X, 0⟩
def varY : HypRing K h := ⟨0, 1⟩
@[simp] lemma varX_A : (varX (K := K) (h := h)).A = Polynomial.X := rfl
@[simp] lemma varX_B : (varX (K := K) (h := h)).B = 0 := rfl
@[simp] lemma varY_A : (varY (K := K) (h := h)).A = 0 := rfl
@[simp] lemma varY_B : (varY (K := K) (h := h)).B = 1 := rfl
lemma varX_pow (n : ℕ) : (varX (K := K) (h := h)) ^ n = ofPoly (Polynomial.X ^ n) := by rw [show varX = ofPolyHom Polynomial.X from rfl, ← map_pow, ofPolyHom_apply]
lemma varY_sq : (varY (K := K) (h := h)) ^ 2 = ofPoly h := by apply HypRing.ext <;> simp [pow_two, ofPoly]
lemma ofPoly_eq_aeval_varX (p : K[X]) : ofPoly (h := h) p = Polynomial.aeval varX p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, ← hp, ← hq]; apply HypRing.ext <;> simp [ofPoly]
  | monomial n a => rw [aeval_monomial, varX_pow]; apply HypRing.ext <;> simp [ofPoly, C_mul_X_pow_eq_monomial]
lemma eq_aeval_add_mul_varY (u : HypRing K h) : u = Polynomial.aeval varX u.A + Polynomial.aeval varX u.B * varY := by rw [← ofPoly_eq_aeval_varX, ← ofPoly_eq_aeval_varX]; apply HypRing.ext <;> simp [ofPoly]
/-- Involutive conjugation `A + B * Y ↦ A - B * Y`. -/
def conj (u : HypRing K h) : HypRing K h := ⟨u.A, -u.B⟩
def conjHom : HypRing K h →+* HypRing K h where
  toFun := conj
  map_one' := by apply HypRing.ext <;> simp [conj]
  map_mul' _ _ := by apply HypRing.ext <;> simp [conj, add_comm]
  map_zero' := by apply HypRing.ext <;> simp [conj]
  map_add' _ _ := by apply HypRing.ext <;> simp [conj, add_comm]
@[simp] lemma conjHom_apply (u : HypRing K h) : conjHom u = conj u := rfl
@[simp] lemma conj_A (u : HypRing K h) : (conj u).A = u.A := rfl
@[simp] lemma conj_B (u : HypRing K h) : (conj u).B = -u.B := rfl
@[simp] lemma conj_varX : conj (varX (K := K) (h := h)) = varX := by apply HypRing.ext <;> simp [conj]
@[simp] lemma conj_varY : conj (varY (K := K) (h := h)) = -varY := by apply HypRing.ext <;> simp [conj]
/-- Point evaluation homomorphism `HypRing K h →+* K` at `(x0, y0)` with `y0^2 = h(x0)`. -/
def evalRingHom (x0 y0 : K) (hy : y0 ^ 2 = h.eval x0) : HypRing K h →+* K where
  toFun u := u.A.eval x0 + u.B.eval x0 * y0
  map_one' := by simp
  map_mul' _ _ := by simp only [mul_A, mul_B, eval_add, eval_mul, ← hy]; ring
  map_zero' := by simp
  map_add' _ _ := by simp; ring
@[simp] lemma evalRingHom_apply (x0 y0 : K) (hy : y0 ^ 2 = h.eval x0) (u : HypRing K h) : evalRingHom x0 y0 hy u = u.A.eval x0 + u.B.eval x0 * y0 := rfl
lemma evalRingHom_neg_eq_comp_conj (x0 y0 : K) (hy : y0 ^ 2 = h.eval x0) (hy' : (-y0) ^ 2 = h.eval x0) (u : HypRing K h) : evalRingHom x0 (-y0) hy' u = evalRingHom x0 y0 hy (conj u) := by simp [conj]
/-- Weighted degree `w(A + B Y) = max(2 deg A, 2 deg B + deg h)` (with `w(0) = 0`). -/
def wdeg (u : HypRing K h) : ℕ := max (if u.A = 0 then 0 else 2 * u.A.natDegree) (if u.B = 0 then 0 else 2 * u.B.natDegree + h.natDegree)
/-- Conjugate norm polynomial `N(A + B Y) = A^2 - B^2 h ∈ K[X]`. -/
def normPoly (u : HypRing K h) : K[X] := u.A ^ 2 - u.B ^ 2 * h
@[simp] lemma wdeg_zero : wdeg (0 : HypRing K h) = 0 := by simp [wdeg]
@[simp] lemma wdeg_one : wdeg (1 : HypRing K h) = 0 := by simp [wdeg]
@[simp] lemma wdeg_neg (u : HypRing K h) : wdeg (-u) = wdeg u := by simp [wdeg]
lemma wdeg_algebraMap (c : K) : wdeg (algebraMap K (HypRing K h) c) = 0 := by by_cases hc : c = 0 <;> simp [hc, wdeg]
lemma wdeg_varX [Nontrivial K] : wdeg (varX (K := K) (h := h)) = 2 := by simp [wdeg, X_ne_zero]
lemma wdeg_varY [Nontrivial K] : wdeg (varY (K := K) (h := h)) = h.natDegree := by simp [wdeg]
lemma normPoly_mul (u v : HypRing K h) : normPoly (u * v) = normPoly u * normPoly v := by simp only [normPoly, mul_A, mul_B]; ring
lemma wdeg_add_le (u v : HypRing K h) : wdeg (u + v) ≤ max (wdeg u) (wdeg v) := by
  unfold wdeg
  have hA : (if u.A + v.A = 0 then 0 else 2 * (u.A + v.A).natDegree) ≤ max (if u.A = 0 then 0 else 2 * u.A.natDegree) (if v.A = 0 then 0 else 2 * v.A.natDegree) := by
    by_cases h1 : u.A + v.A = 0; · simp [h1]
    by_cases h2 : u.A = 0; · simp [h2, show v.A ≠ 0 by intro hv; exact h1 (by simp [h2, hv])]
    by_cases h3 : v.A = 0; · simp [h2, h3]
    simp only [h1, h2, h3, ↓reduceIte]; have := natDegree_add_le u.A v.A; omega
  have hB : (if u.B + v.B = 0 then 0 else 2 * (u.B + v.B).natDegree + h.natDegree) ≤ max (if u.B = 0 then 0 else 2 * u.B.natDegree + h.natDegree) (if v.B = 0 then 0 else 2 * v.B.natDegree + h.natDegree) := by
    by_cases h1 : u.B + v.B = 0; · simp [h1]
    by_cases h2 : u.B = 0; · simp [h2, show v.B ≠ 0 by intro hv; exact h1 (by simp [h2, hv])]
    by_cases h3 : v.B = 0; · simp [h2, h3]
    simp only [h1, h2, h3, ↓reduceIte]; have := natDegree_add_le u.B v.B; omega
  exact max_le (le_trans hA (max_le_max (le_max_left _ _) (le_max_left _ _))) (le_trans hB (max_le_max (le_max_right _ _) (le_max_right _ _)))
lemma wdeg_sum_le {ι : Type*} (s : Finset ι) (f : ι → HypRing K h) (D : ℕ) (hf : ∀ i ∈ s, wdeg (f i) ≤ D) : wdeg (∑ i ∈ s, f i) ≤ D := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact le_trans (wdeg_add_le _ _) (max_le (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))
lemma wdeg_smul_le (c : K) (u : HypRing K h) : wdeg (c • u) ≤ wdeg u := by
  unfold wdeg; apply max_le_max
  · by_cases h2 : u.A = 0; · simp [smul_A, h2]
    by_cases h1 : Polynomial.C c * u.A = 0; · simp [smul_A, h1]
    simp only [smul_A, h1, h2, ↓reduceIte]; have := natDegree_C_mul_le c u.A; omega
  · by_cases h2 : u.B = 0; · simp [smul_B, h2]
    by_cases h1 : Polynomial.C c * u.B = 0; · simp [smul_B, h1]
    simp only [smul_B, h1, h2, ↓reduceIte]; have := natDegree_C_mul_le c u.B; omega
end HypRingAlgebra
section HypRingDomain
variable {K : Type*} [Field K] {h : K[X]} {g : ℕ}
/-- **Headline Theorem (Section 1)**: For nonzero `u ∈ HypRing K h` with `h` monic of odd degree
`2 * g + 1`, `normPoly u ≠ 0` and `(normPoly u).natDegree = wdeg u` by even vs odd parity. -/
theorem natDegree_normPoly_eq_wdeg (hm : h.Monic) (hd : h.natDegree = 2 * g + 1) {u : HypRing K h} (hu : u ≠ 0) : normPoly u ≠ 0 ∧ (normPoly u).natDegree = wdeg u := by
  have hh_ne : h ≠ 0 := hm.ne_zero
  by_cases hB : u.B = 0
  · have hA : u.A ≠ 0 := fun h0 => hu (by apply HypRing.ext <;> simp [h0, hB]); rw [show normPoly u = u.A ^ 2 by simp [normPoly, hB]]; exact ⟨pow_ne_zero 2 hA, by rw [natDegree_pow, wdeg]; simp [hA, hB]⟩
  · by_cases hA : u.A = 0
    · rw [show normPoly u = -(u.B ^ 2 * h) by simp [normPoly, hA]]; have hne : u.B ^ 2 * h ≠ 0 := mul_ne_zero (pow_ne_zero 2 hB) hh_ne
      refine ⟨neg_ne_zero.mpr hne, ?_⟩
      rw [natDegree_neg, natDegree_mul (pow_ne_zero 2 hB) hh_ne, natDegree_pow, wdeg]; simp [hA, hB]
    · have hdA : (u.A ^ 2).natDegree = 2 * u.A.natDegree := natDegree_pow u.A 2
      have hdB : (u.B ^ 2 * h).natDegree = 2 * u.B.natDegree + (2 * g + 1) := by rw [natDegree_mul (pow_ne_zero 2 hB) hh_ne, natDegree_pow, hd]
      have hne_deg : (u.A ^ 2).natDegree ≠ (u.B ^ 2 * h).natDegree := by omega
      refine ⟨fun h0 => hne_deg (congrArg Polynomial.natDegree (sub_eq_zero.mp h0)), ?_⟩
      unfold normPoly wdeg; simp only [hA, hB, ↓reduceIte, hd]
      rcases lt_or_gt_of_ne hne_deg with hlt | hgt
      · rw [natDegree_sub_eq_right_of_natDegree_lt hlt, hdB]; omega
      · rw [natDegree_sub_eq_left_of_natDegree_lt hgt, hdA]; omega
lemma mul_ne_zero_of_monic_odd (hm : h.Monic) (hd : h.natDegree = 2 * g + 1) {u v : HypRing K h} (hu : u ≠ 0) (hv : v ≠ 0) : u * v ≠ 0 := fun h0 => by
  have h1 := (natDegree_normPoly_eq_wdeg hm hd hu).1; have h2 := (natDegree_normPoly_eq_wdeg hm hd hv).1; exact mul_ne_zero h1 h2 (by rw [← normPoly_mul, h0]; simp [normPoly])
lemma wdeg_mul_eq (hm : h.Monic) (hd : h.natDegree = 2 * g + 1) {u v : HypRing K h} (hu : u ≠ 0) (hv : v ≠ 0) : wdeg (u * v) = wdeg u + wdeg v := by
  have h1 := natDegree_normPoly_eq_wdeg hm hd hu; have h2 := natDegree_normPoly_eq_wdeg hm hd hv; have h3 := natDegree_normPoly_eq_wdeg hm hd (mul_ne_zero_of_monic_odd hm hd hu hv)
  rw [← h3.2, ← h1.2, ← h2.2, normPoly_mul, natDegree_mul h1.1 h2.1]
lemma wdeg_mul_le (hm : h.Monic) (hd : h.natDegree = 2 * g + 1) (u v : HypRing K h) : wdeg (u * v) ≤ wdeg u + wdeg v := by
  by_cases hu : u = 0; · simp [hu]
  by_cases hv : v = 0; · simp [hv]
  rw [wdeg_mul_eq hm hd hu hv]
lemma wdeg_pow_eq (hm : h.Monic) (hd : h.natDegree = 2 * g + 1) {u : HypRing K h} (hu : u ≠ 0) (n : ℕ) : u ^ n ≠ 0 ∧ wdeg (u ^ n) = n * wdeg u := by
  induction n with
  | zero => simp [show (1 : HypRing K h) ≠ 0 from fun h0 => one_ne_zero (congrArg HypRing.A h0)]
  | succ n ih => rw [pow_succ]; refine ⟨mul_ne_zero_of_monic_odd hm hd ih.1 hu, ?_⟩; rw [wdeg_mul_eq hm hd ih.1 hu, ih.2]; ring
lemma wdeg_smul_eq {c : K} (hc : c ≠ 0) (u : HypRing K h) : wdeg (c • u) = wdeg u := by unfold wdeg; have hC : Polynomial.C c ≠ 0 := C_ne_zero.mpr hc; simp only [smul_A, smul_B, mul_eq_zero, hC, false_or, natDegree_C_mul hc]
lemma wdeg_add_eq_left_of_lt {u v : HypRing K h} (hu : u ≠ 0) (hlt : v = 0 ∨ wdeg v < wdeg u) : u + v ≠ 0 ∧ wdeg (u + v) = wdeg u := by
  rcases hlt with rfl | hlt; · simp [hu]
  have hne : u + v ≠ 0 := fun h0 => by have : u = -v := eq_neg_of_add_eq_zero_left h0; rw [this, wdeg_neg] at hlt; exact lt_irrefl _ hlt
  refine ⟨hne, le_antisymm (le_trans (wdeg_add_le u v) (max_le le_rfl (le_of_lt hlt))) ?_⟩
  have hle : wdeg u ≤ max (wdeg (u + v)) (wdeg v) := by
    conv_lhs => rw [show u = (u + v) + (-v) by ring]
    simpa [wdeg_neg] using wdeg_add_le (u + v) (-v)
  omega
end HypRingDomain

/-! ## Section 2: Denominator-Free Universal Bezout-Hasse-Schmidt Flow `(fgX, fgY)` -/
section PowerSeriesHelpers
def divX {R : Type*} [CommRing R] (s : PowerSeries R) : PowerSeries R := PowerSeries.mk fun n => PowerSeries.coeff (n + 1) s
@[simp] lemma coeff_divX {R : Type*} [CommRing R] (s : PowerSeries R) (n : ℕ) : PowerSeries.coeff n (divX s) = PowerSeries.coeff (n + 1) s := PowerSeries.coeff_mk n _
lemma X_mul_divX_add {R : Type*} [CommRing R] (s : PowerSeries R) : PowerSeries.C (PowerSeries.constantCoeff s) + PowerSeries.X * divX s = s := by apply PowerSeries.ext; intro n; cases n <;> simp
lemma coeff_X_pow_mul_eq_zero {R : Type*} [CommRing R] {m k : ℕ} (h : k < m) (s : PowerSeries R) : PowerSeries.coeff k (PowerSeries.X ^ m * s) = 0 := by
  rw [PowerSeries.coeff_mul]; apply Finset.sum_eq_zero; intro p hp; have : p.1 ≠ m := by have := Finset.mem_antidiagonal.mp hp; omega
  simp [PowerSeries.coeff_X_pow, this]
lemma coeff_X_pow_mul_add {R : Type*} [CommRing R] (m n : ℕ) (s : PowerSeries R) : PowerSeries.coeff (m + n) (PowerSeries.X ^ m * s) = PowerSeries.coeff n s := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single m]
  · simp [PowerSeries.coeff_X_pow]
  · intro b _ hb; simp [PowerSeries.coeff_X_pow, hb]
  · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))
lemma coeff_mul_0 {R : Type*} [CommRing R] (s t : PowerSeries R) : PowerSeries.coeff 0 (s * t) = PowerSeries.coeff 0 s * PowerSeries.coeff 0 t := by simp [PowerSeries.coeff_zero_eq_constantCoeff]
lemma coeff_mul_1 {R : Type*} [CommRing R] (s t : PowerSeries R) : PowerSeries.coeff 1 (s * t) = PowerSeries.coeff 0 s * PowerSeries.coeff 1 t + PowerSeries.coeff 1 s * PowerSeries.coeff 0 t := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; simp [Finset.sum_range_succ]
lemma coeff_mul_2 {R : Type*} [CommRing R] (s t : PowerSeries R) : PowerSeries.coeff 2 (s * t) = PowerSeries.coeff 0 s * PowerSeries.coeff 2 t + PowerSeries.coeff 1 s * PowerSeries.coeff 1 t +
      PowerSeries.coeff 2 s * PowerSeries.coeff 0 t := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; simp [Finset.sum_range_succ]
lemma pow_prime_pow_eq_C_add_X_pow {R : Type*} [CommRing R] (p d : ℕ) [Fact (Nat.Prime p)] [CharP R p] (s : PowerSeries R) : s ^ (p ^ d) = PowerSeries.C ((PowerSeries.constantCoeff s) ^ (p ^ d)) +
      PowerSeries.X ^ (p ^ d) * (divX s) ^ (p ^ d) := by
  have : CharP (PowerSeries R) p := charP_of_injective_ringHom PowerSeries.C_injective p
  conv_lhs => rw [← X_mul_divX_add s]
  rw [add_pow_char_pow, ← map_pow, mul_pow]
/-- Negating the formal indeterminate `z ↦ -z` on `PowerSeries R`. -/
def negZ {R : Type*} [CommRing R] : PowerSeries R →+* PowerSeries R where
  toFun s := PowerSeries.mk fun n => (-1 : R) ^ n * PowerSeries.coeff n s
  map_one' := by apply PowerSeries.ext; intro n; cases n <;> simp
  map_mul' s t := by
    apply PowerSeries.ext; intro n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.mem_antidiagonal.mp hp, pow_add]; ring
  map_zero' := by apply PowerSeries.ext; intro n; simp
  map_add' s t := by apply PowerSeries.ext; intro n; simp [mul_add]
@[simp] lemma coeff_negZ {R : Type*} [CommRing R] (s : PowerSeries R) (n : ℕ) : PowerSeries.coeff n (negZ s) = (-1 : R) ^ n * PowerSeries.coeff n s := by
  change PowerSeries.coeff n (PowerSeries.mk fun m => (-1 : R) ^ m * PowerSeries.coeff m s) = _; exact PowerSeries.coeff_mk n _
@[simp] lemma negZ_C {R : Type*} [CommRing R] (a : R) : negZ (PowerSeries.C a) = PowerSeries.C a := by apply PowerSeries.ext; intro n; cases n <;> simp
@[simp] lemma negZ_X {R : Type*} [CommRing R] : negZ (PowerSeries.X : PowerSeries R) = -PowerSeries.X := by
  apply PowerSeries.ext; intro n; match n with
  | 0 => simp
  | 1 => simp [PowerSeries.coeff_X]
  | n + 2 => simp [PowerSeries.coeff_X]
/-- Denominator-free Taylor expansion valid in every characteristic (zero division by `p`):
`p(s + δ) = p(s) + p'(s) * δ + δ^2 * q`. -/
lemma aeval_add_eq_taylor {K S : Type*} [CommRing K] [CommRing S] [Algebra K S] (p : K[X]) (s δ : S) : ∃ q : S, Polynomial.aeval (s + δ) p = Polynomial.aeval s p + Polynomial.aeval s (derivative p) * δ + δ ^ 2 * q := by
  have hpow : ∀ n : ℕ, ∃ q : S, (s + δ) ^ n = s ^ n + (n : S) * s ^ (n - 1) * δ + δ ^ 2 * q := by
    intro n; induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      rcases ih with ⟨q, hq⟩
      cases n with
      | zero => exact ⟨0, by simp⟩
      | succ n =>
        refine ⟨q * (s + δ) + ((n + 1 : ℕ) : S) * s ^ n, ?_⟩
        rw [pow_succ, hq]; simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring
  induction p using Polynomial.induction_on' with
  | add p1 p2 ih1 ih2 =>
    rcases ih1 with ⟨q1, hq1⟩; rcases ih2 with ⟨q2, hq2⟩
    refine ⟨q1 + q2, ?_⟩; rw [map_add, map_add, derivative_add, map_add, hq1, hq2]; ring
  | monomial n c =>
    rcases hpow n with ⟨q, hq⟩
    refine ⟨algebraMap K S c * q, ?_⟩
    rw [aeval_monomial, aeval_monomial, derivative_monomial, aeval_monomial, hq]; simp only [map_mul, map_natCast]; ring
lemma isCoprime_derivative_of_squarefree {K : Type*} [Field K] [Fintype K] {h : K[X]} (hsf : Squarefree h) : IsCoprime h (derivative h) := PerfectField.separable_iff_squarefree.mpr hsf
end PowerSeriesHelpers
section BezoutFlow
variable {K : Type*} [Field K]
/-- Denominator-free universal odd-characteristic Bezout-Hasse-Schmidt flow `(X_n, Y_n)`
solving `Y(z)^2 = h(X(z))` in `PowerSeries (HypRing K h)` with zero division by `p`. -/
def flowXY (h U V : K[X]) : ℕ → HypRing K h × HypRing K h
  | 0 => (varX, varY)
  | 1 => ((2 : K) • varY, ofPoly (derivative h))
  | k + 2 =>
    let Xt : PowerSeries (HypRing K h) := ∑ j : Fin (k + 2), PowerSeries.C (flowXY h U V j.1).1 * PowerSeries.X ^ j.1
    let Yt : PowerSeries (HypRing K h) := ∑ j : Fin (k + 2), PowerSeries.C (flowXY h U V j.1).2 * PowerSeries.X ^ j.1
    let Rk : HypRing K h := PowerSeries.coeff (k + 2) (Polynomial.aeval Xt h - Yt ^ 2)
    if (k + 2) % 2 = 0 then
      let Pk := Rk.A; let Ak := (-V * Pk) % h; let qk := (-V * Pk) / h
      let Bk := Polynomial.C (2 : K)⁻¹ * (U * Pk - derivative h * qk); (⟨Ak, 0⟩, ⟨0, Bk⟩)
    else (0, ⟨Polynomial.C (2 : K)⁻¹ * Rk.B, 0⟩)
def flowX (h U V : K[X]) (n : ℕ) : HypRing K h := (flowXY h U V n).1
def flowY (h U V : K[X]) (n : ℕ) : HypRing K h := (flowXY h U V n).2
def fgX (h U V : K[X]) : PowerSeries (HypRing K h) := PowerSeries.mk (flowX h U V)
def fgY (h U V : K[X]) : PowerSeries (HypRing K h) := PowerSeries.mk (flowY h U V)
@[simp] lemma coeff_fgX (h U V : K[X]) (n : ℕ) : PowerSeries.coeff n (fgX h U V) = flowX h U V n := PowerSeries.coeff_mk n _
@[simp] lemma coeff_fgY (h U V : K[X]) (n : ℕ) : PowerSeries.coeff n (fgY h U V) = flowY h U V n := PowerSeries.coeff_mk n _
lemma flowX_zero (h U V : K[X]) : flowX h U V 0 = varX := by simp [flowX, flowXY]
lemma flowY_zero (h U V : K[X]) : flowY h U V 0 = varY := by simp [flowY, flowXY]
lemma flowX_one (h U V : K[X]) : flowX h U V 1 = (2 : K) • varY := by simp [flowX, flowXY]
lemma flowY_one (h U V : K[X]) : flowY h U V 1 = ofPoly (derivative h) := by simp [flowY, flowXY]
/-- Combined involution `conjNegZ`: applies `conj` on `HypRing` coefficients and `z ↦ -z`. -/
def conjNegZ {h : K[X]} : PowerSeries (HypRing K h) →+* PowerSeries (HypRing K h) := negZ.comp (PowerSeries.map conjHom)
@[simp] lemma coeff_conjNegZ {h : K[X]} (s : PowerSeries (HypRing K h)) (n : ℕ) : PowerSeries.coeff n (conjNegZ s) = (-1 : HypRing K h) ^ n * conj (PowerSeries.coeff n s) := by simp [conjNegZ]
lemma algebraMap_K_ps {h : K[X]} (c : K) : algebraMap K (PowerSeries (HypRing K h)) c = PowerSeries.C (algebraMap K (HypRing K h) c) := by
  rw [IsScalarTower.algebraMap_apply K (HypRing K h) (PowerSeries (HypRing K h)), PowerSeries.algebraMap_eq]
lemma flowXY_parity (h U V : K[X]) (n : ℕ) : (n % 2 = 0 → (flowX h U V n).B = 0 ∧ (flowY h U V n).A = 0) ∧ (n % 2 ≠ 0 → (flowX h U V n).A = 0 ∧ (flowY h U V n).B = 0) := by
  match n with
  | 0 => simp [flowX, flowY, flowXY]
  | 1 => simp [flowX, flowY, flowXY]
  | k + 2 =>
    unfold flowX flowY flowXY; split_ifs with hev
    · exact ⟨fun _ => ⟨rfl, rfl⟩, fun hne => absurd hev hne⟩
    · exact ⟨fun h0 => absurd h0 hev, fun _ => ⟨rfl, rfl⟩⟩
lemma conjNegZ_trunc (h U V : K[X]) (N : ℕ) : conjNegZ (∑ j : Fin N, PowerSeries.C (flowX h U V j.1) * PowerSeries.X ^ j.1) = ∑ j : Fin N, PowerSeries.C (flowX h U V j.1) * PowerSeries.X ^ j.1 ∧
    conjNegZ (∑ j : Fin N, PowerSeries.C (flowY h U V j.1) * PowerSeries.X ^ j.1) = -(∑ j : Fin N, PowerSeries.C (flowY h U V j.1) * PowerSeries.X ^ j.1) := by
  have hX_map : conjNegZ (PowerSeries.X : PowerSeries (HypRing K h)) = -PowerSeries.X := by simp [conjNegZ, PowerSeries.map_X]
  have hC_map : ∀ u : HypRing K h, conjNegZ (PowerSeries.C u) = PowerSeries.C (conj u) := fun u => by simp [conjNegZ, PowerSeries.map_C]
  constructor
  · rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, hC_map, hX_map]
    by_cases hev : j.1 % 2 = 0
    · obtain ⟨k, hk⟩ : ∃ k, j.1 = 2 * k := ⟨j.1 / 2, by omega⟩
      have hB := (flowXY_parity h U V j.1).1 hev |>.1; have hcj : conj (flowX h U V j.1) = flowX h U V j.1 := by apply HypRing.ext <;> simp [conj, hB]
      rw [hcj, hk, pow_mul, neg_sq, ← pow_mul]
    · obtain ⟨k, hk⟩ : ∃ k, j.1 = 2 * k + 1 := ⟨j.1 / 2, by omega⟩
      have hA := (flowXY_parity h U V j.1).2 hev |>.1; have hcj : conj (flowX h U V j.1) = -flowX h U V j.1 := by apply HypRing.ext <;> simp [conj, hA]
      rw [hcj, hk, pow_succ, pow_mul, neg_sq, ← pow_mul, map_neg]; ring
  · rw [map_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, hC_map, hX_map]
    by_cases hev : j.1 % 2 = 0
    · obtain ⟨k, hk⟩ : ∃ k, j.1 = 2 * k := ⟨j.1 / 2, by omega⟩
      have hA := (flowXY_parity h U V j.1).1 hev |>.2; have hcj : conj (flowY h U V j.1) = -flowY h U V j.1 := by apply HypRing.ext <;> simp [conj, hA]
      rw [hcj, hk, pow_mul, neg_sq, ← pow_mul, map_neg]; ring
    · obtain ⟨k, hk⟩ : ∃ k, j.1 = 2 * k + 1 := ⟨j.1 / 2, by omega⟩
      have hB := (flowXY_parity h U V j.1).2 hev |>.2; have hcj : conj (flowY h U V j.1) = flowY h U V j.1 := by apply HypRing.ext <;> simp [conj, hB]
      rw [hcj, hk, pow_succ, pow_mul, neg_sq, ← pow_mul]; ring
lemma conjNegZ_fgX_and_fgY (h U V : K[X]) : conjNegZ (fgX h U V) = fgX h U V ∧ conjNegZ (fgY h U V) = -fgY h U V := by
  constructor <;> (apply PowerSeries.ext; intro n; simp only [coeff_conjNegZ, coeff_fgX, coeff_fgY, map_neg])
  · by_cases hev : n % 2 = 0
    · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩; have hB := (flowXY_parity h U V (2 * k)).1 hev |>.1
      have hcj : conj (flowX h U V (2 * k)) = flowX h U V (2 * k) := by apply HypRing.ext <;> simp [conj, hB]
      rw [hcj, pow_mul, neg_one_sq, one_pow, one_mul]
    · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩; have hA := (flowXY_parity h U V (2 * k + 1)).2 hev |>.1
      have hcj : conj (flowX h U V (2 * k + 1)) = -flowX h U V (2 * k + 1) := by apply HypRing.ext <;> simp [conj, hA]
      rw [hcj, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]; ring
  · by_cases hev : n % 2 = 0
    · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩; have hA := (flowXY_parity h U V (2 * k)).1 hev |>.2
      have hcj : conj (flowY h U V (2 * k)) = -flowY h U V (2 * k) := by apply HypRing.ext <;> simp [conj, hA]
      rw [hcj, pow_mul, neg_one_sq, one_pow, one_mul]
    · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩; have hB := (flowXY_parity h U V (2 * k + 1)).2 hev |>.2
      have hcj : conj (flowY h U V (2 * k + 1)) = flowY h U V (2 * k + 1) := by apply HypRing.ext <;> simp [conj, hB]
      rw [hcj, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]; ring
lemma conjNegZ_aeval {h : K[X]} {s : PowerSeries (HypRing K h)} (hs : conjNegZ s = s) (p : K[X]) : conjNegZ (Polynomial.aeval s p) = Polynomial.aeval s p := by
  induction p using Polynomial.induction_on' with
  | add p1 p2 ih1 ih2 => simp [map_add, ih1, ih2]
  | monomial n c =>
    simp only [aeval_monomial, map_mul, map_pow, hs, algebraMap_K_ps]
    have hc : conjNegZ (PowerSeries.C (algebraMap K (HypRing K h) c)) = PowerSeries.C (algebraMap K (HypRing K h) c) := by simp only [conjNegZ, RingHom.comp_apply, PowerSeries.map_C, negZ_C]; congr 1; apply HypRing.ext <;> simp [conj]
    rw [hc]
lemma coeff_aeval_zero {h : K[X]} (s : PowerSeries (HypRing K h)) (p : K[X]) (h0 : PowerSeries.coeff 0 s = varX) : PowerSeries.coeff 0 (Polynomial.aeval s p) = ofPoly p := by
  rw [ofPoly_eq_aeval_varX]
  induction p using Polynomial.induction_on' with
  | add p1 p2 ih1 ih2 => simp [map_add, ih1, ih2]
  | monomial n c => rw [aeval_monomial, aeval_monomial, algebraMap_K_ps, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff, h0]
lemma sub_trunc_eq_X_pow_mul {R : Type*} [CommRing R] (s : PowerSeries R) (n : ℕ) : ∃ tail : PowerSeries R, s = (∑ j : Fin n, PowerSeries.C (PowerSeries.coeff j.1 s) * PowerSeries.X ^ j.1) + PowerSeries.X ^ n * tail ∧
      PowerSeries.coeff 0 tail = PowerSeries.coeff n s := by
  let tail : PowerSeries R := PowerSeries.mk fun m => PowerSeries.coeff (n + m) s
  refine ⟨tail, ?_, by simp [tail]⟩
  apply PowerSeries.ext; intro m
  rw [map_add, map_sum]
  have hsum : ∑ j : Fin n, PowerSeries.coeff m (PowerSeries.C (PowerSeries.coeff j.1 s) * PowerSeries.X ^ j.1) = if m < n then PowerSeries.coeff m s else 0 := by
    by_cases hm : m < n
    · simp only [hm, ↓reduceIte]; rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      · intro j _ hj; have hne : m ≠ j.1 := fun heq => hj (Fin.ext heq.symm); simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hm, ↓reduceIte]; refine Finset.sum_eq_zero fun j _ => ?_
      have hne : m ≠ j.1 := by omega
      simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, hne]
  rw [hsum]; by_cases hm : m < n
  · simp only [hm, ↓reduceIte]; rw [coeff_X_pow_mul_eq_zero hm, add_zero]
  · simp only [hm, ↓reduceIte]; rw [zero_add]
    conv_rhs => rw [show m = n + (m - n) by omega, coeff_X_pow_mul_add]
    simp [tail, show n + (m - n) = m by omega]
/-- **Headline Theorem (Section 2)**: The denominator-free universal odd-characteristic
Bezout-Hasse-Schmidt flow `(fgX, fgY)` satisfies `fgY^2 = h(fgX)` identically in
`PowerSeries (HypRing K h)` for ALL `(2 : K) ≠ 0` and ALL genera `g ≥ 1`. -/
theorem fgY_sq_eq_eval_fgX {h U V : K[X]} (h2 : (2 : K) ≠ 0) (hbez : U * h + V * derivative h = 1) : (fgY h U V) ^ 2 = Polynomial.aeval (fgX h U V) h := by
  symm; rw [← sub_eq_zero]; apply PowerSeries.ext; intro n; rw [map_zero]
  match n with
  | 0 => rw [map_sub, coeff_aeval_zero _ h (by simp [flowX_zero]), pow_two, coeff_mul_0, coeff_fgY, flowY_zero, ← pow_two, varY_sq, sub_self]
  | 1 =>
    obtain ⟨tX, htX, htX0⟩ := sub_trunc_eq_X_pow_mul (fgX h U V) 1; obtain ⟨q, hq⟩ := aeval_add_eq_taylor h (PowerSeries.C varX) (PowerSeries.X ^ 1 * tX)
    have hX0 : (∑ j : Fin 1, PowerSeries.C (PowerSeries.coeff j.1 (fgX h U V)) * PowerSeries.X ^ j.1) = PowerSeries.C varX := by simp [flowX_zero]
    rw [hX0] at htX
    have h1a : PowerSeries.coeff 1 (Polynomial.aeval (fgX h U V) h) = ofPoly (derivative h) * ((2 : K) • varY) := by
      rw [htX, hq, map_add, map_add]
      have hc0 : PowerSeries.coeff 1 (Polynomial.aeval (PowerSeries.C (varX (K := K) (h := h))) h) = 0 := by
        have haev : ∀ p : K[X], Polynomial.aeval (PowerSeries.C (varX (K := K) (h := h))) p = PowerSeries.C (Polynomial.aeval varX p) := fun p => by
          induction p using Polynomial.induction_on' with
          | add p1 p2 ih1 ih2 => simp [map_add, ih1, ih2]
          | monomial m c => simp [aeval_monomial, algebraMap_K_ps]
        rw [haev h, PowerSeries.coeff_C]; simp
      have hc1 : PowerSeries.coeff 1 (Polynomial.aeval (PowerSeries.C varX) (derivative h) * (PowerSeries.X ^ 1 * tX)) = ofPoly (derivative h) * ((2 : K) • varY) := by
        rw [← mul_assoc, mul_comm (Polynomial.aeval _ _) (PowerSeries.X ^ 1), mul_assoc]; have hsh := coeff_X_pow_mul_add 1 0 (Polynomial.aeval (PowerSeries.C varX) (derivative h) * tX); simp only [Nat.add_zero] at hsh
        rw [hsh, coeff_mul_0, coeff_aeval_zero _ _ (by simp), htX0, coeff_fgX, flowX_one]
      have hc2 : PowerSeries.coeff 1 ((PowerSeries.X ^ 1 * tX) ^ 2 * q) = 0 := by rw [mul_pow, ← pow_mul, mul_assoc]; exact coeff_X_pow_mul_eq_zero (by omega) _
      rw [hc0, hc1, hc2, zero_add, add_zero]
    rw [map_sub, h1a, pow_two, coeff_mul_1, coeff_fgY, coeff_fgY, flowY_zero, flowY_one]
    apply HypRing.ext <;> simp [ofPoly, map_ofNat]; ring
  | k + 2 =>
    set n := k + 2; let Xt : PowerSeries (HypRing K h) := ∑ j : Fin n, PowerSeries.C (flowX h U V j.1) * PowerSeries.X ^ j.1; let Yt : PowerSeries (HypRing K h) := ∑ j : Fin n, PowerSeries.C (flowY h U V j.1) * PowerSeries.X ^ j.1
    obtain ⟨tX, htX, htX0⟩ := sub_trunc_eq_X_pow_mul (fgX h U V) n; obtain ⟨tY, htY, htY0⟩ := sub_trunc_eq_X_pow_mul (fgY h U V) n
    have hXt_eq : (∑ j : Fin n, PowerSeries.C (PowerSeries.coeff j.1 (fgX h U V)) * PowerSeries.X ^ j.1) = Xt := by refine Finset.sum_congr rfl fun j _ => by simp [coeff_fgX]
    have hYt_eq : (∑ j : Fin n, PowerSeries.C (PowerSeries.coeff j.1 (fgY h U V)) * PowerSeries.X ^ j.1) = Yt := by refine Finset.sum_congr rfl fun j _ => by simp [coeff_fgY]
    rw [hXt_eq] at htX; rw [hYt_eq] at htY
    have hXt0 : PowerSeries.coeff 0 Xt = varX := by
      simp only [Xt, map_sum]; rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp [flowX_zero]
      · intro j _ hj; have : (0 : ℕ) ≠ j.1 := fun h0 => hj (Fin.ext h0.symm); simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, this]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hYt0 : PowerSeries.coeff 0 Yt = varY := by
      simp only [Yt, map_sum]; rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp [flowY_zero]
      · intro j _ hj; have : (0 : ℕ) ≠ j.1 := fun h0 => hj (Fin.ext h0.symm); simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, this]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    obtain ⟨q, hq⟩ := aeval_add_eq_taylor h Xt (PowerSeries.X ^ n * tX)
    have hca : PowerSeries.coeff n (Polynomial.aeval (fgX h U V) h) = PowerSeries.coeff n (Polynomial.aeval Xt h) + ofPoly (derivative h) * flowX h U V n := by
      rw [htX, hq, map_add, map_add]
      have h1 : PowerSeries.coeff n (Polynomial.aeval Xt (derivative h) * (PowerSeries.X ^ n * tX)) = ofPoly (derivative h) * flowX h U V n := by
        rw [← mul_assoc, mul_comm (Polynomial.aeval Xt (derivative h)), mul_assoc]
        conv_lhs => rw [show n = n + 0 by omega, coeff_X_pow_mul_add]
        rw [coeff_mul_0, coeff_aeval_zero Xt (derivative h) hXt0, htX0, coeff_fgX]
      have h2' : PowerSeries.coeff n ((PowerSeries.X ^ n * tX) ^ 2 * q) = 0 := by rw [mul_pow, ← pow_mul, mul_assoc]; exact coeff_X_pow_mul_eq_zero (by omega) _
      rw [h1, h2', add_zero]
    have hcy : PowerSeries.coeff n ((fgY h U V) ^ 2) = PowerSeries.coeff n (Yt ^ 2) + ((2 : K) • varY) * flowY h U V n := by
      have hsq : (fgY h U V) ^ 2 = Yt ^ 2 + PowerSeries.X ^ n * ((PowerSeries.C (2 : HypRing K h) * Yt) * tY) + PowerSeries.X ^ (2 * n) * tY ^ 2 := by
        rw [htY]; have : (PowerSeries.X ^ n * tY) ^ 2 = PowerSeries.X ^ (2 * n) * tY ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm n 2]
        rw [add_sq, this]; simp only [map_ofNat]; ring
      have h2n : PowerSeries.coeff n (PowerSeries.X ^ (2 * n) * tY ^ 2) = 0 := coeff_X_pow_mul_eq_zero (by omega) _; rw [hsq, map_add, map_add, h2n, add_zero]
      have hmid : PowerSeries.coeff n (PowerSeries.X ^ n * (PowerSeries.C (2 : HypRing K h) * Yt * tY)) = ((2 : K) • varY) * flowY h U V n := by
        conv_lhs => rw [show n = n + 0 by omega, coeff_X_pow_mul_add]
        rw [coeff_mul_0, coeff_mul_0, PowerSeries.coeff_zero_C, hYt0, htY0, coeff_fgY]; rw [Algebra.smul_def, map_ofNat]
      rw [hmid]
    rw [map_sub, hca, hcy]; set Rk : HypRing K h := PowerSeries.coeff n (Polynomial.aeval Xt h - Yt ^ 2)
    have hRk_sym : (-1 : HypRing K h) ^ n * conj Rk = Rk := by
      have hS : conjNegZ (Polynomial.aeval Xt h - Yt ^ 2) = Polynomial.aeval Xt h - Yt ^ 2 := by obtain ⟨hX_s, hY_s⟩ := conjNegZ_trunc h U V n; rw [map_sub, conjNegZ_aeval hX_s h, map_pow, hY_s, neg_sq]
      rw [← coeff_conjNegZ (Polynomial.aeval Xt h - Yt ^ 2) n]; exact congrArg (PowerSeries.coeff n) hS
    have hcomb : PowerSeries.coeff n (Polynomial.aeval Xt h) + ofPoly (derivative h) * flowX h U V n - (PowerSeries.coeff n (Yt ^ 2) + ((2 : K) • varY) * flowY h U V n) =
        Rk + ofPoly (derivative h) * flowX h U V n - ((2 : K) • varY) * flowY h U V n := by
      simp only [Rk, map_sub]; ring
    rw [hcomb]; have h2C : Polynomial.C (2 : K) * Polynomial.C (2 : K)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h2, map_one]
    have hfx : flowX h U V n = (flowXY h U V (k + 2)).1 := rfl; have hfy : flowY h U V n = (flowXY h U V (k + 2)).2 := rfl; rw [hfx, hfy]; unfold flowXY; split_ifs with hev
    · have hRkB : Rk.B = 0 := by
        obtain ⟨m, hm⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩; rw [hm, pow_mul, neg_one_sq, one_pow, one_mul] at hRk_sym; have hB := congrArg HypRing.B hRk_sym; simp only [conj_B] at hB
        have h2B : Polynomial.C (2 : K) * Rk.B = 0 := by
          have : Rk.B + Rk.B = 0 := by linear_combination -hB
          simpa [map_ofNat, two_mul] using this
        exact (mul_eq_zero.mp h2B).resolve_left (C_ne_zero.mpr h2)
      have hdiv := EuclideanDomain.div_add_mod (-V * Rk.A) h
      apply HypRing.ext
      · simp only [sub_A, add_A, mul_A, ofPoly_A, ofPoly_B, smul_A, smul_B, varY_A, varY_B,
          zero_mul, mul_zero, add_zero, zero_add, mul_one, zero_A]
        change Rk.A + derivative h * ((-V * Rk.A) % h) - Polynomial.C (2 : K) * (Polynomial.C (2 : K)⁻¹ * (U * Rk.A - derivative h * ((-V * Rk.A) / h))) * h = 0
        linear_combination -h * (U * Rk.A - derivative h * ((-V * Rk.A) / h)) * h2C + derivative h * hdiv - Rk.A * hbez
      · simp [hRkB]
    · have hRkA : Rk.A = 0 := by
        obtain ⟨m, hm⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩; rw [hm, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul] at hRk_sym; have hA := congrArg HypRing.A hRk_sym; simp only [neg_A, conj_A] at hA
        have h2A : Polynomial.C (2 : K) * Rk.A = 0 := by
          have : Rk.A + Rk.A = 0 := by linear_combination -hA
          simpa [map_ofNat, two_mul] using this
        exact (mul_eq_zero.mp h2A).resolve_left (C_ne_zero.mpr h2)
      apply HypRing.ext
      · simp [hRkA]
      · simp only [sub_B, mul_B, smul_A, smul_B, varY_A, varY_B, zero_B, mul_zero, add_zero, zero_add, mul_one]; change Rk.B - Polynomial.C (2 : K) * (Polynomial.C (2 : K)⁻¹ * Rk.B) = 0; linear_combination -Rk.B * h2C
/-- Weighted-degree growth predicate `∀ k, wdeg (coeff k s) ≤ c + step * k`. -/
def HasWdegBound {h : K[X]} (s : PowerSeries (HypRing K h)) (step c : ℕ) : Prop := ∀ k : ℕ, wdeg (PowerSeries.coeff k s) ≤ c + step * k
lemma hasWdegBound_add {h : K[X]} {s t : PowerSeries (HypRing K h)} {step c : ℕ} (hs : HasWdegBound s step c) (ht : HasWdegBound t step c) : HasWdegBound (s + t) step c :=
  fun k => by rw [map_add]; exact le_trans (wdeg_add_le _ _) (max_le (hs k) (ht k))
lemma hasWdegBound_sub {h : K[X]} {s t : PowerSeries (HypRing K h)} {step c : ℕ} (hs : HasWdegBound s step c) (ht : HasWdegBound t step c) : HasWdegBound (s - t) step c := by
  rw [sub_eq_add_neg]; exact hasWdegBound_add hs fun k => by rw [map_neg, wdeg_neg]; exact ht k
lemma hasWdegBound_mul {h : K[X]} {g step c1 c2 : ℕ} (hm : h.Monic) (hd : h.natDegree = 2 * g + 1) {s t : PowerSeries (HypRing K h)} (hs : HasWdegBound s step c1) (ht : HasWdegBound t step c2) :
    HasWdegBound (s * t) step (c1 + c2) := fun k => by
  rw [PowerSeries.coeff_mul]; refine wdeg_sum_le _ _ _ fun p hp => ?_
  have hsum := Finset.mem_antidiagonal.mp hp; have h1 := wdeg_mul_le hm hd (PowerSeries.coeff p.1 s) (PowerSeries.coeff p.2 t); have h2 := hs p.1; have h3 := ht p.2; have hmul : step * p.1 + step * p.2 = step * k := by rw [← mul_add, hsum]
  omega
lemma hasWdegBound_aeval {h : K[X]} {g step : ℕ} (hm : h.Monic) (hd : h.natDegree = 2 * g + 1) {s : PowerSeries (HypRing K h)} (hs : HasWdegBound s step 2) (p : K[X]) :
    HasWdegBound (Polynomial.aeval s p) step (if p = 0 then 0 else 2 * p.natDegree) := by
  by_cases hp : p = 0; · simp [hp, HasWdegBound]
  simp only [hp, ↓reduceIte]
  have hpow : ∀ i : ℕ, HasWdegBound (s ^ i) step (2 * i) := fun i => by
    induction i with
    | zero => intro m; cases m <;> simp
    | succ i ih => rw [pow_succ, show 2 * (i + 1) = 2 * i + 2 by omega]; exact hasWdegBound_mul hm hd ih hs
  intro k
  conv_lhs => rw [p.as_sum_range, map_sum, map_sum]
  refine wdeg_sum_le _ _ _ fun i hi => ?_
  have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); rw [aeval_monomial, algebraMap_K_ps, PowerSeries.coeff_C_mul, ← Algebra.smul_def]; exact le_trans (wdeg_smul_le _ _) (le_trans (hpow i k) (by omega))
lemma hasWdegBound_fgX_and_fgY {h U V : K[X]} {g : ℕ} (hg : 1 ≤ g) (hm : h.Monic) (hd : h.natDegree = 2 * g + 1) (h2 : (2 : K) ≠ 0) (hbez : U * h + V * derivative h = 1) :
    HasWdegBound (fgX h U V) (2 * g - 1) 2 ∧ HasWdegBound (fgY h U V) (2 * g - 1) (2 * g + 1) := by
  have hmain : ∀ n : ℕ, wdeg (flowX h U V n) ≤ 2 + (2 * g - 1) * n ∧ wdeg (flowY h U V n) ≤ (2 * g + 1) + (2 * g - 1) * n := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => rw [flowX_zero, flowY_zero, wdeg_varX, wdeg_varY, hd]; omega
      | 1 =>
        rw [flowX_one, flowY_one]; have h1 : wdeg ((2 : K) • varY (h := h)) ≤ 2 * g + 1 := by exact le_trans (wdeg_smul_le _ _) (by rw [wdeg_varY, hd])
        have h2' : wdeg (ofPoly (h := h) (derivative h)) ≤ 4 * g := by
          unfold wdeg ofPoly; simp only [↓reduceIte, Nat.max_zero]
          by_cases hd0 : derivative h = 0; · simp [hd0]
          simp only [hd0, ↓reduceIte]; have := natDegree_derivative_le h; omega
        omega
      | k + 2 =>
        set m := k + 2; let Xt : PowerSeries (HypRing K h) := ∑ j : Fin m, PowerSeries.C (flowX h U V j.1) * PowerSeries.X ^ j.1; let Yt : PowerSeries (HypRing K h) := ∑ j : Fin m, PowerSeries.C (flowY h U V j.1) * PowerSeries.X ^ j.1
        have hXt : HasWdegBound Xt (2 * g - 1) 2 := fun r => by
          rw [map_sum]; refine wdeg_sum_le _ _ _ fun j _ => ?_
          rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
          by_cases hr : r = j.1; · simp only [hr, ↓reduceIte, mul_one]; exact (ih j.1 j.2).1
          · simp [hr]
        have hYt : HasWdegBound Yt (2 * g - 1) (2 * g + 1) := fun r => by
          rw [map_sum]; refine wdeg_sum_le _ _ _ fun j _ => ?_
          rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
          by_cases hr : r = j.1; · simp only [hr, ↓reduceIte, mul_one]; exact (ih j.1 j.2).2
          · simp [hr]
        have hR : wdeg (PowerSeries.coeff m (Polynomial.aeval Xt h - Yt ^ 2)) ≤ (4 * g + 2) + (2 * g - 1) * m := by
          have ha := hasWdegBound_aeval hm hd hXt h; have ha' : HasWdegBound (Polynomial.aeval Xt h) (2 * g - 1) (4 * g + 2) := by simpa [hm.ne_zero, hd, show 2 * (2 * g + 1) = 4 * g + 2 by omega] using ha
          have hy : HasWdegBound (Yt ^ 2) (2 * g - 1) (4 * g + 2) := by rw [pow_two, show 4 * g + 2 = (2 * g + 1) + (2 * g + 1) by omega]; exact hasWdegBound_mul hm hd hYt hYt
          exact hasWdegBound_sub ha' hy m
        set Rk := PowerSeries.coeff m (Polynomial.aeval Xt h - Yt ^ 2); have hfx : flowX h U V m = (flowXY h U V (k + 2)).1 := rfl; have hfy : flowY h U V m = (flowXY h U V (k + 2)).2 := rfl
        have h2m : 2 * (2 * g - 1) ≤ (2 * g - 1) * m := by rw [mul_comm]; exact Nat.mul_le_mul_left (2 * g - 1) (by omega : 2 ≤ m)
        rw [hfx, hfy]; unfold flowXY; split_ifs with hev
        · set Pk := Rk.A; set Ak := (-V * Pk) % h; set qk := (-V * Pk) / h; set Bk := Polynomial.C (2 : K)⁻¹ * (U * Pk - derivative h * qk)
          have hAk_deg : Ak = 0 ∨ Ak.natDegree ≤ 2 * g := by
            by_cases h0 : Ak = 0; · left; exact h0
            right
            have hlt : Ak.natDegree < h.natDegree := natDegree_mod_lt (-V * Pk) (by omega : h.natDegree ≠ 0); omega
          have hwx : wdeg (⟨Ak, 0⟩ : HypRing K h) ≤ 2 + (2 * g - 1) * m := by
            unfold wdeg; simp only [↓reduceIte, Nat.max_zero]
            rcases hAk_deg with h0 | hle
            · simp [h0]
            · by_cases h0 : Ak = 0; · simp [h0]
              simp only [h0, ↓reduceIte]; omega
          have hwy : wdeg (⟨0, Bk⟩ : HypRing K h) ≤ (2 * g + 1) + (2 * g - 1) * m := by
            unfold wdeg; simp only [↓reduceIte, Nat.zero_max, hd]
            by_cases hB0 : Bk = 0; · simp [hB0]
            simp only [hB0, ↓reduceIte]; have h2C : Polynomial.C (2 : K) * Polynomial.C (2 : K)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h2, map_one]
            have hdiv := EuclideanDomain.div_add_mod (-V * Pk) h
            have h2hB : Polynomial.C (2 : K) * (h * Bk) = Pk + derivative h * Ak := by dsimp only [Bk]; linear_combination h * (U * Pk - derivative h * qk) * h2C - derivative h * hdiv + Pk * hbez
            have hd_lhs : (Polynomial.C (2 : K) * (h * Bk)).natDegree = (2 * g + 1) + Bk.natDegree := by rw [natDegree_C_mul h2, natDegree_mul hm.ne_zero hB0, hd]
            have hd_Pk : 2 * Pk.natDegree ≤ (4 * g + 2) + (2 * g - 1) * m := by
              by_cases hP0 : Pk = 0; · simp [hP0]
              have hle : 2 * Pk.natDegree ≤ wdeg Rk := by unfold wdeg; simp only [Pk, hP0, ↓reduceIte]; exact le_max_left _ _
              omega
            have hd_dA : 2 * (derivative h * Ak).natDegree ≤ (4 * g + 2) + (2 * g - 1) * m := by
              have h1 : (derivative h * Ak).natDegree ≤ (derivative h).natDegree + Ak.natDegree := natDegree_mul_le
              have h2'' : (derivative h).natDegree ≤ 2 * g := by have := natDegree_derivative_le h; omega
              have h3 : Ak.natDegree ≤ 2 * g := by
                rcases hAk_deg with h0 | hle
                · simp [h0]
                · exact hle
              omega
            have hd_rhs : (Pk + derivative h * Ak).natDegree ≤ max Pk.natDegree (derivative h * Ak).natDegree := natDegree_add_le _ _; rw [← h2hB, hd_lhs] at hd_rhs; omega
          exact ⟨hwx, hwy⟩
        · refine ⟨by simp, ?_⟩; change wdeg (⟨Polynomial.C (2 : K)⁻¹ * Rk.B, 0⟩ : HypRing K h) ≤ (2 * g + 1) + (2 * g - 1) * m; unfold wdeg; simp only [↓reduceIte, Nat.max_zero]
          by_cases hQ : Rk.B = 0; · simp [hQ]
          have hCne : Polynomial.C (2 : K)⁻¹ * Rk.B ≠ 0 := mul_ne_zero (C_ne_zero.mpr (inv_ne_zero h2)) hQ; simp only [hCne, ↓reduceIte, natDegree_C_mul (inv_ne_zero h2)]
          have hle : 2 * Rk.B.natDegree + (2 * g + 1) ≤ wdeg Rk := by unfold wdeg; simp only [hQ, ↓reduceIte, hd]; exact le_max_right _ _
          omega
  exact ⟨fun k => by simpa [coeff_fgX] using (hmain k).1, fun k => by simpa [coeff_fgY] using (hmain k).2⟩
/-- The Bezout-Hasse-Schmidt translation `K`-algebra homomorphism `tau : HypRing K h →ₐ[K] (HypRing K h)⟦z⟧`. -/
def tau (h U V : K[X]) (h2 : (2 : K) ≠ 0) (hbez : U * h + V * derivative h = 1) : HypRing K h →ₐ[K] PowerSeries (HypRing K h) where
  toFun u := Polynomial.aeval (fgX h U V) u.A + Polynomial.aeval (fgX h U V) u.B * fgY h U V
  map_one' := by simp
  map_mul' _ _ := by simp only [mul_A, mul_B, map_add, map_mul, ← fgY_sq_eq_eval_fgX h2 hbez]; ring
  map_zero' := by simp
  map_add' _ _ := by simp; ring
  commutes' _ := by simp
lemma coeff_zero_tau {h U V : K[X]} (h2 : (2 : K) ≠ 0) (hbez : U * h + V * derivative h = 1) (u : HypRing K h) : PowerSeries.coeff 0 (tau h U V h2 hbez u) = u := by
  rw [tau, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, map_add, coeff_aeval_zero _ _ (by simp [flowX_zero]), coeff_mul_0, coeff_aeval_zero _ _ (by simp [flowX_zero]), coeff_fgY, flowY_zero,
    ofPoly_eq_aeval_varX, ofPoly_eq_aeval_varX, ← eq_aeval_add_mul_varY]
/-- The `k`-th denominator-free Bezout-Hasse-Schmidt operator `Δ^(k) : HypRing K h →ₗ[K] HypRing K h`. -/
def Delta (h U V : K[X]) (h2 : (2 : K) ≠ 0) (hbez : U * h + V * derivative h = 1) (k : ℕ) : HypRing K h →ₗ[K] HypRing K h := (PowerSeries.coeff k).restrictScalars K |>.comp (tau h U V h2 hbez).toLinearMap
@[simp] lemma Delta_apply {h U V : K[X]} (h2 : (2 : K) ≠ 0) (hbez : U * h + V * derivative h = 1) (k : ℕ) (u : HypRing K h) : Delta h U V h2 hbez k u = PowerSeries.coeff k (tau h U V h2 hbez u) := rfl
/-- **Headline Theorem (Section 2)**: Weighted-degree growth `wdeg (Delta k φ) ≤ wdeg φ + (2 * g - 1) * k`. -/
theorem wdeg_Delta_le {h U V : K[X]} {g : ℕ} (hg : 1 ≤ g) (hm : h.Monic) (hd : h.natDegree = 2 * g + 1) (h2 : (2 : K) ≠ 0) (hbez : U * h + V * derivative h = 1) (k : ℕ) (φ : HypRing K h) :
    wdeg (Delta h U V h2 hbez k φ) ≤ wdeg φ + (2 * g - 1) * k := by
  obtain ⟨hX, hY⟩ := hasWdegBound_fgX_and_fgY hg hm hd h2 hbez; have hA := hasWdegBound_aeval hm hd hX φ.A
  have hB : HasWdegBound (Polynomial.aeval (fgX h U V) φ.B * fgY h U V) (2 * g - 1) (if φ.B = 0 then 0 else 2 * φ.B.natDegree + (2 * g + 1)) := by
    by_cases h0 : φ.B = 0; · simp [h0, HasWdegBound]
    simp only [h0, ↓reduceIte]; have h1 := hasWdegBound_aeval hm hd hX φ.B; simp only [h0, ↓reduceIte] at h1; exact hasWdegBound_mul hm hd h1 hY
  rw [Delta_apply]; change wdeg (PowerSeries.coeff k (Polynomial.aeval (fgX h U V) φ.A + Polynomial.aeval (fgX h U V) φ.B * fgY h U V)) ≤ wdeg φ + (2 * g - 1) * k; rw [map_add]; refine le_trans (wdeg_add_le _ _) (max_le ?_ ?_)
  · exact le_trans (hA k) (by unfold wdeg; omega)
  · exact le_trans (hB k) (by unfold wdeg; rw [hd]; omega)
/-- **Headline Theorem (Section 2)**: Universal finite-field Frobenius annihilation for `k < |K|`:
`Delta k (φ * ψ ^ q) = Delta k φ * ψ ^ q` across ALL odd characteristics. -/
theorem Delta_mul_frob [Fintype K] {h U V : K[X]} (h2 : (2 : K) ≠ 0) (hbez : U * h + V * derivative h = 1) {k : ℕ} (hk : k < Fintype.card K) (φ ψ : HypRing K h) : Delta h U V h2 hbez k (φ * ψ ^ Fintype.card K) =
      Delta h U V h2 hbez k φ * ψ ^ Fintype.card K := by
  have hcp : CharP K (ringChar K) := ringChar.charP K; obtain ⟨d, hp, hq⟩ := FiniteField.card K (ringChar K); have hfp : Fact (Nat.Prime (ringChar K)) := ⟨hp⟩
  rw [Delta_apply, Delta_apply, map_mul, map_pow, hq, pow_prime_pow_eq_C_add_X_pow (ringChar K) (d : ℕ) (tau h U V h2 hbez ψ)]
  have h0 : PowerSeries.constantCoeff (tau h U V h2 hbez ψ) = ψ := by rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact coeff_zero_tau h2 hbez ψ
  rw [h0, mul_add, map_add, mul_comm (tau h U V h2 hbez φ) (PowerSeries.C (ψ ^ (ringChar K ^ (d : ℕ)))), PowerSeries.coeff_C_mul, mul_comm (ψ ^ (ringChar K ^ (d : ℕ)))]
  have hz : PowerSeries.coeff k (tau h U V h2 hbez φ * (PowerSeries.X ^ (ringChar K ^ (d : ℕ)) * (divX (tau h U V h2 hbez ψ)) ^ (ringChar K ^ (d : ℕ)))) = 0 := by
    rw [← mul_assoc, mul_comm (tau h U V h2 hbez φ), mul_assoc]; exact coeff_X_pow_mul_eq_zero (by omega) _
  rw [hz, add_zero]
lemma tau_mul_conjNegZ_tau {h U V : K[X]} (h2 : (2 : K) ≠ 0) (hbez : U * h + V * derivative h = 1) (φ : HypRing K h) : tau h U V h2 hbez φ * conjNegZ (tau h U V h2 hbez φ) = Polynomial.aeval (fgX h U V) (normPoly φ) := by
  obtain ⟨hfgX, hfgY⟩ := conjNegZ_fgX_and_fgY h U V; change (Polynomial.aeval (fgX h U V) φ.A + Polynomial.aeval (fgX h U V) φ.B * fgY h U V) * conjNegZ (Polynomial.aeval (fgX h U V) φ.A + Polynomial.aeval (fgX h U V) φ.B * fgY h U V) = _
  simp only [map_add, map_mul, conjNegZ_aeval hfgX, hfgY, normPoly, map_sub, map_pow, ← fgY_sq_eq_eval_fgX h2 hbez]; ring
end BezoutFlow

/-! ## Section 3: Weierstrass Semigroup `W = ⟨2, 2g + 1⟩`, Triangle Counting & Auxiliary `Φ` -/
section StepanovAuxPoly
/-- Realizable weights `≤ M` in the hyperelliptic Weierstrass semigroup `W = ⟨2, 2g + 1⟩`
(omitting the `g` odd gaps `{1, 3, ..., 2g - 1}`). -/
def orders (g M : ℕ) : Finset ℕ := (Finset.range (M + 1)).filter fun m => m % 2 = 0 ∨ 2 * g + 1 ≤ m
lemma mem_orders_iff {g M m : ℕ} : m ∈ orders g M ↔ m ≤ M ∧ (m % 2 = 0 ∨ 2 * g + 1 ≤ m) := by simp [orders, Finset.mem_filter, Finset.mem_range]
lemma card_orders {g M : ℕ} (hM : 2 * g - 1 ≤ M) : (orders g M).card = M + 1 - g := by
  have hcomp := Finset.card_filter_add_card_filter_not (s := Finset.range (M + 1)) (p := fun m => m % 2 = 0 ∨ 2 * g + 1 ≤ m); rw [Finset.card_range] at hcomp
  have hgaps : ((Finset.range (M + 1)).filter fun m => ¬(m % 2 = 0 ∨ 2 * g + 1 ≤ m)) = (Finset.range g).image fun i => 2 * i + 1 := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, not_or, not_le]
    constructor
    · rintro ⟨_, hodd, hlt⟩; exact ⟨m / 2, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩; refine ⟨by omega, by omega, by omega⟩
  have hcard_gaps : ((Finset.range (M + 1)).filter fun m => ¬(m % 2 = 0 ∨ 2 * g + 1 ≤ m)).card = g := by rw [hgaps, Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
  change (orders g M).card + _ = M + 1 at hcomp; rw [hcard_gaps] at hcomp; omega
/-- Top-row truncation parameter `A_top` for exact `unk = eqs + 1` at `J = R + 2 * g - 1`. -/
def topA (q g R : ℕ) : ℕ := g * R ^ 2 + (g - 1) * R + (2 * g - 1) * (g - 1) - (g - 1) * q
/-- Per-layer upper weight bound `amax q g R b` (top row truncated to `topA`). -/
def amax (q g R b : ℕ) : ℕ := if b = R + 2 * g - 1 then topA q g R else q - 1 - b
def varIdx (q g R : ℕ) : Finset (Σ _ : ℕ, ℕ) := (orders g (R + 2 * g - 1)).sigma fun b => orders g (amax q g R b)
def eqIdx (q g R : ℕ) : Finset (Σ _ : ℕ, ℕ) := (Finset.range R).sigma fun k => orders g (q - 1 + (2 * g - 1) * k)
/-- Unified Stepanov admissibility predicate for parameters `(q, g, R)`. -/
def StepanovParams (q g R : ℕ) : Prop := 1 ≤ g ∧ 2 ≤ R ∧ R ^ 2 + R + 2 * g ≤ q ∧ R + 4 * g - 1 ≤ q ∧ (g - 1) * q + (2 * g - 1) ≤ g * R ^ 2 + (g - 1) * R + (2 * g - 1) * (g - 1)
lemma two_mul_sum_sub_range (M m : ℕ) (hm : m ≤ M) : 2 * ∑ b ∈ Finset.range (m + 1), (M - b) = 2 * (m + 1) * M - (m + 1) * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih (by omega)]; have h1 : (m + 1) * m ≤ 2 * (m + 1) * M := by nlinarith
    have h2 : (m + 1 + 1) * (m + 1) ≤ 2 * (m + 1 + 1) * M := by nlinarith
    zify [h1, h2, show m + 1 ≤ M by omega]; ring
lemma sum_odd_gaps_sub (M g : ℕ) (hM : 2 * g ≤ M + 1) : ∑ i ∈ Finset.range g, (M - (2 * i + 1)) = g * M - g ^ 2 := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [Finset.sum_range_succ, ih (by omega)]; have h1 : g ^ 2 ≤ g * M := by nlinarith
    have h2 : (g + 1) ^ 2 ≤ (g + 1) * M := by nlinarith
    zify [h1, h2, show 2 * g + 1 ≤ M by omega]; ring
/-- **Headline Theorem (Section 3)**: Exact general-genus triangle counting identity
`(varIdx q g R).card = (eqIdx q g R).card + 1` for all `g ≥ 1`. -/
theorem card_varIdx_eq_card_eqIdx_add_one {q g R : ℕ} (hp : StepanovParams q g R) : (varIdx q g R).card = (eqIdx q g R).card + 1 := by
  obtain ⟨hg, hR, hRq, hJ4g, htop_lb⟩ := hp; set J := R + 2 * g - 1
  have heq_card : (eqIdx q g R).card = ∑ k ∈ Finset.range R, (q - g + (2 * g - 1) * k) := by
    rw [eqIdx, Finset.card_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [card_orders (by omega)]; omega
  have h2eq : 2 * (eqIdx q g R).card = 2 * R * (q - g) + (2 * g - 1) * (R * (R - 1)) := by
    rw [heq_card, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum, mul_add, mul_left_comm 2 (2 * g - 1), mul_comm 2 (∑ x ∈ Finset.range R, x), Finset.sum_range_id_mul_two]; ring
  have hvar_card : (varIdx q g R).card = ∑ b ∈ orders g J, (amax q g R b + 1 - g) := by
    rw [varIdx, Finset.card_sigma]; refine Finset.sum_congr rfl fun b hb => card_orders ?_
    have hb' := (mem_orders_iff.mp hb).1; unfold amax; split_ifs
    · unfold topA; omega
    · omega
  have hJ_mem : J ∈ orders g J := mem_orders_iff.mpr ⟨le_rfl, Or.inr (by omega)⟩
  have hsplit : (varIdx q g R).card = (topA q g R + 1 - g) + ∑ b ∈ (orders g J).erase J, (q - g - b) := by
    rw [hvar_card, ← Finset.add_sum_erase _ _ hJ_mem]; have hJ_top : amax q g R J = topA q g R := by simp [amax, J]
    rw [hJ_top]; congr 1
    refine Finset.sum_congr rfl fun b hb => ?_
    have hne : b ≠ R + 2 * g - 1 := (Finset.mem_erase.mp hb).1; have hle := (mem_orders_iff.mp (Finset.mem_erase.mp hb).2).1; simp only [amax, hne, ↓reduceIte]; omega
  have herase_eq : (orders g J).erase J = orders g (J - 1) := by ext b; simp only [Finset.mem_erase, mem_orders_iff]; omega
  have hsum_below : ∑ b ∈ orders g (J - 1), (q - g - b) + ∑ i ∈ Finset.range g, (q - g - (2 * i + 1)) = ∑ b ∈ Finset.range J, (q - g - b) := by
    have hpart := Finset.sum_filter_add_sum_filter_not (s := Finset.range J) (p := fun b => b % 2 = 0 ∨ 2 * g + 1 ≤ b) (f := fun b => q - g - b)
    have hord : orders g (J - 1) = (Finset.range J).filter fun b => b % 2 = 0 ∨ 2 * g + 1 ≤ b := by ext b; simp only [mem_orders_iff, Finset.mem_filter, Finset.mem_range]; omega
    have hgap : ((Finset.range J).filter fun b => ¬(b % 2 = 0 ∨ 2 * g + 1 ≤ b)) = (Finset.range g).image fun i => 2 * i + 1 := by
      ext b; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, not_or, not_le]
      constructor
      · rintro ⟨_, hodd, hlt⟩; exact ⟨b / 2, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩; refine ⟨by omega, by omega, by omega⟩
    rw [hord, ← hpart]; congr 1; rw [hgap, Finset.sum_image (fun _ _ _ _ h => by omega)]
  have h2full : 2 * ∑ b ∈ Finset.range J, (q - g - b) = 2 * J * (q - g) - J * (J - 1) := by simpa [show J - 1 + 1 = J by omega] using two_mul_sum_sub_range (q - g) (J - 1) (by omega)
  have hgaps_sum := sum_odd_gaps_sub (q - g) g (by omega); have htop_le : (g - 1) * q ≤ g * R ^ 2 + (g - 1) * R + (2 * g - 1) * (g - 1) := by omega
  have hz : (2 * (varIdx q g R).card : ℤ) = 2 * ((eqIdx q g R).card + 1) := by
    have h2eq_z : (2 * (eqIdx q g R).card : ℤ) = 2 * (R : ℤ) * ((q : ℤ) - g) + (2 * (g : ℤ) - 1) * ((R : ℤ) * ((R : ℤ) - 1)) := by zify [show g ≤ q by omega, show 1 ≤ 2 * g by omega, show 1 ≤ R by omega] at h2eq; exact h2eq
    have h2full_z : (2 * (∑ b ∈ Finset.range J, (q - g - b) : ℕ) : ℤ) = 2 * (J : ℤ) * ((q : ℤ) - g) - (J : ℤ) * ((J : ℤ) - 1) := by
      have hJ_le : J - 1 ≤ 2 * (q - g) := by omega
      have hle : J * (J - 1) ≤ 2 * J * (q - g) := by
        calc J * (J - 1) ≤ J * (2 * (q - g)) := Nat.mul_le_mul_left J hJ_le
          _ = 2 * J * (q - g) := by ring
      zify [hle, show g ≤ q by omega, show 1 ≤ J by omega] at h2full; simpa [Nat.cast_sum] using h2full
    have hgap_z : ((∑ i ∈ Finset.range g, (q - g - (2 * i + 1)) : ℕ) : ℤ) = (g : ℤ) * ((q : ℤ) - g) - (g : ℤ) ^ 2 := by
      have hg_le : g ≤ q - g := by omega
      have hle : g ^ 2 ≤ g * (q - g) := by nlinarith
      zify [hle, show g ≤ q by omega] at hgaps_sum; simpa [Nat.cast_sum] using hgaps_sum
    have hbel_z : ((∑ b ∈ orders g (J - 1), (q - g - b) : ℕ) : ℤ) + ((∑ i ∈ Finset.range g, (q - g - (2 * i + 1)) : ℕ) : ℤ) = ((∑ b ∈ Finset.range J, (q - g - b) : ℕ) : ℤ) := by exact_mod_cast hsum_below
    have htop_z : ((topA q g R + 1 - g : ℕ) : ℤ) = (g : ℤ) * (R : ℤ) ^ 2 + ((g : ℤ) - 1) * (R : ℤ) + (2 * (g : ℤ) - 1) * ((g : ℤ) - 1) - ((g : ℤ) - 1) * (q : ℤ) + 1 - g := by
      have h1 : g ≤ topA q g R + 1 := by unfold topA; omega
      zify [h1]; unfold topA; zify [htop_le, hg, show 1 ≤ 2 * g by omega]
    have hvar_z : ((varIdx q g R).card : ℤ) = ((topA q g R + 1 - g : ℕ) : ℤ) + ((∑ b ∈ orders g (J - 1), (q - g - b) : ℕ) : ℤ) := by rw [hsplit, herase_eq]; push_cast; rfl
    have hJ_z : (J : ℤ) = (R : ℤ) + 2 * (g : ℤ) - 1 := by dsimp only [J]; zify [show 1 ≤ R + 2 * g by omega]
    rw [hvar_z]; linear_combination 2 * htop_z + h2full_z - 2 * hgap_z + 2 * hbel_z - h2eq_z + (2 * ((q : ℤ) - g) - (J : ℤ) - ((R : ℤ) + 2 * g - 2)) * hJ_z
  omega
/-- **Headline Theorem (Section 3)**: Strict underdetermination `(eqIdx q g R).card < (varIdx q g R).card`. -/
theorem card_unknowns_gt_card_eqs {q g R : ℕ} (hp : StepanovParams q g R) : (eqIdx q g R).card < (varIdx q g R).card := by rw [card_varIdx_eq_card_eqIdx_add_one hp]; omega
section AuxPolyConstruction
variable {K : Type*} [Field K]
def basisEl {h : K[X]} (g m : ℕ) : HypRing K h := if m % 2 = 0 then ⟨Polynomial.X ^ (m / 2), 0⟩ else ⟨0, Polynomial.X ^ ((m - (2 * g + 1)) / 2)⟩
lemma basisEl_ne_zero_and_wdeg {h : K[X]} {g m : ℕ} (hd : h.natDegree = 2 * g + 1) (hm : m % 2 = 0 ∨ 2 * g + 1 ≤ m) : basisEl (K := K) (h := h) g m ≠ 0 ∧ wdeg (basisEl (K := K) (h := h) g m) = m := by
  unfold basisEl; split_ifs with hev
  · have hne : (Polynomial.X ^ (m / 2) : K[X]) ≠ 0 := pow_ne_zero _ X_ne_zero; exact ⟨fun h0 => hne (congrArg HypRing.A h0), by unfold wdeg; simp [hne]; omega⟩
  · have hge : 2 * g + 1 ≤ m := hm.resolve_left hev; have hne : (Polynomial.X ^ ((m - (2 * g + 1)) / 2) : K[X]) ≠ 0 := pow_ne_zero _ X_ne_zero; exact ⟨fun h0 => hne (congrArg HypRing.B h0), by unfold wdeg; simp [hne, hd]; omega⟩
def wcoeff {h : K[X]} (g m : ℕ) : HypRing K h →ₗ[K] K where
  toFun u := if m % 2 = 0 then u.A.coeff (m / 2) else u.B.coeff ((m - (2 * g + 1)) / 2)
  map_add' _ _ := by split_ifs <;> simp
  map_smul' _ _ := by split_ifs <;> simp
lemma eq_zero_of_wdeg_le_of_wcoeff_eq_zero {h : K[X]} {g M : ℕ} (hd : h.natDegree = 2 * g + 1) {u : HypRing K h} (hM : wdeg u ≤ M) (hc : ∀ m ∈ orders g M, wcoeff g m u = 0) : u = 0 := by
  apply HypRing.ext
  · ext j; simp only [zero_A, coeff_zero]
    by_cases hA : u.A = 0; · simp [hA]
    by_cases hj : j ≤ u.A.natDegree
    · have h0 := hc (2 * j) (mem_orders_iff.mpr
        ⟨by unfold wdeg at hM; simp [hA] at hM; omega, Or.inl (by omega)⟩)
      simpa [wcoeff, show (2 * j) % 2 = 0 by omega, show 2 * j / 2 = j by omega] using h0
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · ext j; simp only [zero_B, coeff_zero]
    by_cases hB : u.B = 0; · simp [hB]
    by_cases hj : j ≤ u.B.natDegree
    · have h0 := hc (2 * j + (2 * g + 1)) (mem_orders_iff.mpr
        ⟨by unfold wdeg at hM; simp [hB, hd] at hM; omega, Or.inr (by omega)⟩)
      simpa [wcoeff, show (2 * j + (2 * g + 1)) % 2 ≠ 0 by omega, show (2 * j + (2 * g + 1) - (2 * g + 1)) / 2 = j by omega] using h0
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
def stepanovMap (h U V : K[X]) (h2 : (2 : K) ≠ 0) (hbez : U * h + V * derivative h = 1) (q g R : ℕ) : (varIdx q g R → K) →ₗ[K] (eqIdx q g R → K) where
  toFun c e := wcoeff g e.1.2 (∑ p : varIdx q g R, c p • (Delta h U V h2 hbez e.1.1 (basisEl g p.1.2) * basisEl g p.1.1))
  map_add' _ _ := by ext e; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]
  map_smul' _ _ := by ext e; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, ← Finset.smul_sum, map_smul]
lemma exists_ne_zero_mem_ker_of_card_lt {α β : Type*} [Fintype α] [Fintype β] (f : (α → K) →ₗ[K] (β → K)) (hlt : Fintype.card β < Fintype.card α) : ∃ x : α → K, x ≠ 0 ∧ f x = 0 := by
  have hrk := LinearMap.finrank_range_add_finrank_ker f; have hle : Module.finrank K (LinearMap.range f) ≤ Module.finrank K (β → K) := Submodule.finrank_le _; rw [Module.finrank_fintype_fun_eq_card K] at hrk hle
  have hpos : 0 < Module.finrank K (LinearMap.ker f) := by omega
  have hne : LinearMap.ker f ≠ ⊥ := fun h0 => by rw [h0, finrank_bot] at hpos; omega
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hne with ⟨x, hx, hx0⟩
  exact ⟨x, hx0, LinearMap.mem_ker.mp hx⟩
/-- **Headline Theorem (Section 3)**: Existence of nonzero auxiliary `Φ ∈ HypRing K h` with
explicit weight bound `(R + g) * q + g * R^2 + (g - 1) * R + (2 * g - 1) * (g - 1)` vanishing to
order `R` under `Delta k` at every affine point `(x0, y0)` on `y^2 = h(x)`. -/
theorem exists_nonzero_aux_poly [Fintype K] {h U V : K[X]} {g R : ℕ} (hm : h.Monic) (hd : h.natDegree = 2 * g + 1) (h2 : (2 : K) ≠ 0) (hbez : U * h + V * derivative h = 1) (hp : StepanovParams (Fintype.card K) g R) :
    ∃ Φ : HypRing K h, Φ ≠ 0 ∧ wdeg Φ ≤ (R + g) * Fintype.card K + g * R ^ 2 + (g - 1) * R + (2 * g - 1) * (g - 1) ∧ ∀ (x0 y0 : K) (hy : y0 ^ 2 = h.eval x0), ∀ k < R, evalRingHom x0 y0 hy (Delta h U V h2 hbez k Φ) = 0 := by
  set q := Fintype.card K; have hlt : Fintype.card (eqIdx q g R) < Fintype.card (varIdx q g R) := by simpa [Fintype.card_coe] using card_unknowns_gt_card_eqs hp
  obtain ⟨hg, hR, hRq, hJ4g, htop_lb⟩ := hp; obtain ⟨c, hc_ne, hc_ker⟩ := exists_ne_zero_mem_ker_of_card_lt (stepanovMap h U V h2 hbez q g R) hlt
  let term : varIdx q g R → HypRing K h := fun p => c p • (basisEl g p.1.2 * (basisEl g p.1.1) ^ q); let Φ : HypRing K h := ∑ p : varIdx q g R, term p
  have hmem : ∀ p : varIdx q g R, p.1.1 ≤ R + 2 * g - 1 ∧ (p.1.1 % 2 = 0 ∨ 2 * g + 1 ≤ p.1.1) ∧ p.1.2 ≤ amax q g R p.1.1 ∧ (p.1.2 % 2 = 0 ∨ 2 * g + 1 ≤ p.1.2) := fun p => by
    have hp' := Finset.mem_sigma.mp p.2; exact ⟨(mem_orders_iff.mp hp'.1).1, (mem_orders_iff.mp hp'.1).2, (mem_orders_iff.mp hp'.2).1, (mem_orders_iff.mp hp'.2).2⟩
  have htop_ub : topA q g R ≤ q - 1 - (R + 2 * g - 1) := by
    unfold topA; have hstep : R ^ 2 + R + 2 * g - 1 + 1 ≤ q := by omega
    have hmul : g * (R ^ 2 + R + 2 * g - 1) + 1 ≤ g * q := by have h1 := Nat.mul_le_mul_left g hstep; rw [mul_add, mul_one] at h1; omega
    have h1 : (g - 1) * q ≤ g * R ^ 2 + (g - 1) * R + (2 * g - 1) * (g - 1) := by omega
    zify [h1, show 1 ≤ q by omega, show R + 2 * g - 1 ≤ q - 1 by omega, show 1 ≤ R + 2 * g by omega, hg, show 1 ≤ 2 * g by omega]
    have hmul_z : (g : ℤ) * ((R : ℤ) ^ 2 + R + 2 * g - 1) + 1 ≤ (g : ℤ) * q := by zify [show 1 ≤ R ^ 2 + R + 2 * g by omega] at hmul; exact hmul
    linarith
  have h_ab_le : ∀ p : varIdx q g R, p.1.2 + p.1.1 ≤ q - 1 := fun p => by
    obtain ⟨hb, _, ha, _⟩ := hmem p; unfold amax at ha; split_ifs at ha with htop
    · rw [htop]; omega
    · omega
  have h_a_lt_q : ∀ p : varIdx q g R, p.1.2 < q := fun p => by have := h_ab_le p; omega
  have hinj : ∀ p1 p2 : varIdx q g R, p1.1.2 + q * p1.1.1 = p2.1.2 + q * p2.1.1 → p1 = p2 := by
    intro p1 p2 heq; have hq0 : 0 < q := by omega
    have hb_eq : p1.1.1 = p2.1.1 := by have h1 := congrArg (· / q) heq; rw [Nat.add_mul_div_left _ _ hq0, Nat.add_mul_div_left _ _ hq0, Nat.div_eq_of_lt (h_a_lt_q p1), Nat.div_eq_of_lt (h_a_lt_q p2), zero_add, zero_add] at h1; exact h1
    exact Subtype.ext (Sigma.ext hb_eq (heq_of_eq (by rw [hb_eq] at heq; omega)))
  have hterm_wdeg : ∀ p : varIdx q g R, c p ≠ 0 → term p ≠ 0 ∧ wdeg (term p) = p.1.2 + q * p.1.1 := by
    intro p hcp; obtain ⟨_, hb1, _, ha1⟩ := hmem p; have ha := basisEl_ne_zero_and_wdeg (K := K) (h := h) hd ha1; have hb := basisEl_ne_zero_and_wdeg (K := K) (h := h) hd hb1; have hbp := wdeg_pow_eq hm hd hb.1 q
    have hne := mul_ne_zero_of_monic_odd hm hd ha.1 hbp.1; have hw := wdeg_mul_eq hm hd ha.1 hbp.1
    refine ⟨fun h0 => hne (by
      have := congrArg ((c p)⁻¹ • ·) h0; simpa [term, smul_smul, inv_mul_cancel₀ hcp] using this),
      by rw [wdeg_smul_eq hcp, hw, ha.2, hbp.2, hb.2]⟩
  have hS_ne : (Finset.univ.filter fun p : varIdx q g R => c p ≠ 0).Nonempty := by
    by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0
    exact hc_ne (funext fun p => by_contra fun hcp => Finset.notMem_empty p (h0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcp⟩))
  obtain ⟨pm, hpm_mem, hpm_max⟩ := Finset.exists_max_image _ (fun p : varIdx q g R => p.1.2 + q * p.1.1) hS_ne; have hpm_info := hterm_wdeg pm (Finset.mem_filter.mp hpm_mem).2
  have hΦ_eq : Φ = term pm + ∑ p ∈ (Finset.univ.filter fun p : varIdx q g R => c p ≠ 0).erase pm, term p := by
    have hsub : Φ = ∑ p ∈ Finset.univ.filter (fun p : varIdx q g R => c p ≠ 0), term p := by rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p _ => by by_cases hcp : c p = 0 <;> simp [term, hcp]
    rw [hsub, ← Finset.add_sum_erase _ _ hpm_mem]
  have hrest_lt : (∑ p ∈ (Finset.univ.filter fun p : varIdx q g R => c p ≠ 0).erase pm, term p) = 0 ∨ wdeg (∑ p ∈ (Finset.univ.filter fun p : varIdx q g R => c p ≠ 0).erase pm, term p) < wdeg (term pm) := by
    by_cases hE : ((Finset.univ.filter fun p : varIdx q g R => c p ≠ 0).erase pm).Nonempty
    · right
      have hlt_each : ∀ p ∈ (Finset.univ.filter fun p : varIdx q g R => c p ≠ 0).erase pm, wdeg (term p) < wdeg (term pm) := fun p hp' => by
        have hpe := Finset.mem_erase.mp hp'; rw [(hterm_wdeg p (Finset.mem_filter.mp hpe.2).2).2, hpm_info.2]; exact lt_of_le_of_ne (hpm_max p hpe.2) (fun heq => hpe.1 (hinj p pm heq))
      obtain ⟨p0, hp0⟩ := hE; have hpos : 0 < wdeg (term pm) := by have := hlt_each p0 hp0; omega
      have hle_sum := wdeg_sum_le _ term (wdeg (term pm) - 1) fun p hp' => by have := hlt_each p hp'; omega
      omega
    · left; rw [Finset.not_nonempty_iff_eq_empty.mp hE, Finset.sum_empty]
  have hΦ_ne_w := wdeg_add_eq_left_of_lt hpm_info.1 hrest_lt; rw [← hΦ_eq] at hΦ_ne_w
  have hΦ_wdeg : wdeg Φ ≤ (R + g) * q + g * R ^ 2 + (g - 1) * R + (2 * g - 1) * (g - 1) := by
    rw [hΦ_ne_w.2, hpm_info.2]; obtain ⟨hb, _, ha, _⟩ := hmem pm; unfold amax at ha; have htop_ge : (g - 1) * q ≤ g * R ^ 2 + (g - 1) * R + (2 * g - 1) * (g - 1) := by omega
    have htop_eq : (R + 2 * g - 1) * q + topA q g R = (R + g) * q + g * R ^ 2 + (g - 1) * R + (2 * g - 1) * (g - 1) := by
      zify [htop_ge, show 1 ≤ R + 2 * g by omega, hg, show 1 ≤ 2 * g by omega]; unfold topA; zify [htop_ge, hg, show 1 ≤ 2 * g by omega]; ring
    split_ifs at ha with htop
    · rw [htop, mul_comm q]; omega
    · have hpm_le : pm.1.1 ≤ R + 2 * g - 2 := by omega
      have hqm : q * pm.1.1 ≤ (R + 2 * g - 2) * q := by rw [mul_comm]; exact Nat.mul_le_mul_right q hpm_le
      have ha_q : pm.1.2 ≤ q := by omega
      have h1 : pm.1.2 + q * pm.1.1 ≤ (R + 2 * g - 1) * q := by
        have : (R + 2 * g - 2) * q + q = (R + 2 * g - 1) * q := by rw [show (R + 2 * g - 2) * q + q = (R + 2 * g - 2 + 1) * q by ring, show R + 2 * g - 2 + 1 = R + 2 * g - 1 by omega]
        omega
      omega
  refine ⟨Φ, hΦ_ne_w.1, hΦ_wdeg, fun x0 y0 hy k hk => ?_⟩
  have hk_lt_q : k < q := by
    have hRle : R ≤ R ^ 2 + R + 2 * g := by omega
    omega
  have hTk_zero : (∑ p : varIdx q g R, c p • (Delta h U V h2 hbez k (basisEl g p.1.2) * basisEl g p.1.1)) = 0 := by
    apply eq_zero_of_wdeg_le_of_wcoeff_eq_zero hd (M := q - 1 + (2 * g - 1) * k)
    · refine wdeg_sum_le _ _ _ fun p _ => le_trans (wdeg_smul_le _ _) ?_
      obtain ⟨_, hb1, _, ha1⟩ := hmem p; have h1 := wdeg_mul_le hm hd (Delta h U V h2 hbez k (basisEl g p.1.2)) (basisEl g p.1.1); have h2' := wdeg_Delta_le hg hm hd h2 hbez k (basisEl g p.1.2)
      rw [(basisEl_ne_zero_and_wdeg hd ha1).2] at h2'; rw [(basisEl_ne_zero_and_wdeg hd hb1).2] at h1; have := h_ab_le p; omega
    · intro m hm'; exact congrFun hc_ker ⟨⟨k, m⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hk, hm'⟩⟩
  have hDΦ : Delta h U V h2 hbez k Φ = ∑ p : varIdx q g R, c p • (Delta h U V h2 hbez k (basisEl g p.1.2) * (basisEl g p.1.1) ^ q) := by
    simp only [Φ, term, map_sum, map_smul]; exact Finset.sum_congr rfl fun p _ => by congr 1; exact Delta_mul_frob h2 hbez hk_lt_q _ _
  have hev_smul : ∀ (r : K) (u : HypRing K h), evalRingHom x0 y0 hy (r • u) = r * evalRingHom x0 y0 hy u := fun r u => by simp [evalRingHom]; ring
  rw [hDΦ, map_sum]
  calc ∑ p : varIdx q g R, evalRingHom x0 y0 hy (c p • (Delta h U V h2 hbez k (basisEl g p.1.2) * (basisEl g p.1.1) ^ q)) = ∑ p : varIdx q g R, c p * (evalRingHom x0 y0 hy (Delta h U V h2 hbez k (basisEl g p.1.2)) *
          (evalRingHom x0 y0 hy (basisEl g p.1.1)) ^ q) :=
        Finset.sum_congr rfl fun p _ => by rw [hev_smul, map_mul, map_pow]
    _ = ∑ p : varIdx q g R, c p * (evalRingHom x0 y0 hy (Delta h U V h2 hbez k (basisEl g p.1.2)) * evalRingHom x0 y0 hy (basisEl g p.1.1)) := Finset.sum_congr rfl fun p _ => by rw [FiniteField.pow_card]
    _ = evalRingHom x0 y0 hy (∑ p : varIdx q g R, c p • (Delta h U V h2 hbez k (basisEl g p.1.2) * basisEl g p.1.1)) := by rw [map_sum]; exact Finset.sum_congr rfl fun p _ => by rw [hev_smul, map_mul]
    _ = 0 := by rw [hTk_zero, map_zero]
end AuxPolyConstruction
end StepanovAuxPoly

/-! ## Section 4: Norm Divisibility, Universal Hyperelliptic Weil Bound & Even-Degree Mobius Bridge -/
section NormDivisibilityAndWeil
/-- Quadratic character `quadChar a ∈ {0, 1, -1}` over a field `K`. -/
def quadChar {K : Type*} [Field K] (a : K) : ℤ := if a = 0 then 0 else if IsSquare a then 1 else -1
/-- Character sum `S_P(f) = ∑_{x ∈ K} χ(f(x))` and affine point count `N_aff(h)`. -/
def S_P {K : Type*} [Field K] [Fintype K] (f : K[X]) : ℤ := ∑ x : K, quadChar (f.eval x)
def N_aff {K : Type*} [Field K] [Fintype K] (h : K[X]) : ℕ := (Finset.univ.filter fun p : K × K => p.2 ^ 2 = h.eval p.1).card
lemma ringChar_ne_two {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) : ringChar K ≠ 2 := by intro h; have hc := ringChar.Nat.cast_ringChar (R := K); rw [h] at hc; exact h2 (by simpa using hc)
lemma neg_one_ne_one_of_two_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) : (-1 : K) ≠ 1 := fun h => h2 (by linear_combination -h)
lemma card_odd_of_two_ne_zero {K : Type*} [Field K] [Fintype K] (h2 : (2 : K) ≠ 0) : Odd (Fintype.card K) := by
  have hcp : CharP K (ringChar K) := ringChar.charP K; obtain ⟨d, hp, hq⟩ := FiniteField.card K (ringChar K); rw [hq]; exact Odd.pow (hp.odd_of_ne_two (ringChar_ne_two h2))
lemma quadChar_mul {K : Type*} [Field K] [Fintype K] (h2 : (2 : K) ≠ 0) (a b : K) : quadChar (a * b) = quadChar a * quadChar b := by
  by_cases ha : a = 0; · simp [quadChar, ha]
  by_cases hb : b = 0; · simp [quadChar, hb]
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  have hodd : 2 * (Fintype.card K / 2) = Fintype.card K - 1 := by rcases card_odd_of_two_ne_zero (K := K) h2 with ⟨k, hk⟩; omega
  have hq1 : 1 ≤ Fintype.card K := Fintype.card_pos
  have hpm : ∀ x : K, x ≠ 0 → x ^ (Fintype.card K / 2) = 1 ∨ x ^ (Fintype.card K / 2) = -1 := fun x hx => sq_eq_one_iff.mp (by
      rw [← pow_mul, mul_comm, hodd]; have h1 : x * x ^ (Fintype.card K - 1) = x * 1 := by rw [← pow_succ', Nat.sub_add_cancel hq1, FiniteField.pow_card, mul_one]
      exact mul_left_cancel₀ hx h1)
  have hne : (-1 : K) ≠ 1 := neg_one_ne_one_of_two_ne_zero h2; have hiff := fun {x : K} (hx : x ≠ 0) => FiniteField.isSquare_iff (ringChar_ne_two h2) hx; simp only [quadChar, ha, hb, hab, ↓reduceIte, hiff ha, hiff hb, hiff hab, mul_pow]
  rcases hpm a ha with h1 | h1 <;> rcases hpm b hb with h2' | h2' <;> simp [h1, h2', hne]
lemma quadChar_sq_mul {K : Type*} [Field K] [Fintype K] (h2 : (2 : K) ≠ 0) {c : K} (hc : c ≠ 0) (a : K) : quadChar (c ^ 2 * a) = quadChar a := by
  have hsq : IsSquare (c ^ 2) := ⟨c, pow_two c⟩; have hc1 : quadChar (c ^ 2) = 1 := by simp [quadChar, pow_ne_zero 2 hc, hsq]
  rw [quadChar_mul h2, hc1, one_mul]
lemma N_aff_eq_card_add_S_P {K : Type*} [Field K] [Fintype K] (h2 : (2 : K) ≠ 0) (h : K[X]) : (N_aff h : ℤ) = (Fintype.card K : ℤ) + S_P h := by
  have hcard : N_aff h = ∑ x : K, (Finset.univ.filter fun y : K => y ^ 2 = h.eval x).card := by
    unfold N_aff; rw [show (Finset.univ : Finset (K × K)) = Finset.univ ×ˢ Finset.univ from rfl, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun x _ => by rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hcard, Nat.cast_sum, S_P, show (Fintype.card K : ℤ) = ∑ _x : K, (1 : ℤ) by simp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h0 : h.eval x = 0
  · have hf : (Finset.univ.filter fun y : K => y ^ 2 = h.eval x) = {0} := by ext y; simp [h0]
    rw [hf, Finset.card_singleton]; simp [quadChar, h0]
  · by_cases hsq : IsSquare (h.eval x)
    · rcases hsq with ⟨y0, hy0⟩; have hy0_ne : y0 ≠ 0 := fun h' => h0 (by rw [hy0, h', mul_zero]); have hne_neg : y0 ≠ -y0 := fun h' => h2 (mul_right_cancel₀ hy0_ne (by linear_combination h'))
      have hf : (Finset.univ.filter fun y : K => y ^ 2 = h.eval x) = {y0, -y0} := by ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, hy0, ← pow_two, sq_eq_sq_iff_eq_or_eq_neg]
      have hsq' : IsSquare (h.eval x) := ⟨y0, hy0⟩; rw [hf, Finset.card_pair hne_neg]; simp [quadChar, h0, hsq']
    · have hf : (Finset.univ.filter fun y : K => y ^ 2 = h.eval x) = ∅ := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact fun hy => hsq ⟨y, by rw [← hy, pow_two]⟩
      rw [hf, Finset.card_empty]; simp [quadChar, h0, hsq]
lemma deriv_eval_ne_zero_of_squarefree {K : Type*} [Field K] {h : K[X]} (hsf : Squarefree h) {x0 : K} (hx : h.eval x0 = 0) : h.derivative.eval x0 ≠ 0 := fun hd => by
  rcases dvd_iff_isRoot.mpr hx with ⟨q, hq⟩
  have hderiv : h.derivative = q + (Polynomial.X - Polynomial.C x0) * q.derivative := by rw [hq, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
  have hq0 : q.eval x0 = 0 := by have := congrArg (Polynomial.eval x0) hderiv; simp [hd] at this; exact this.symm
  rcases dvd_iff_isRoot.mpr hq0 with ⟨r, hr⟩
  have hdeg0 := natDegree_eq_zero_of_isUnit (hsf (Polynomial.X - Polynomial.C x0) ⟨r, by rw [hq, hr]; ring⟩); have hdeg1 := natDegree_X_sub_C x0; omega
lemma le_rootMultiplicity_of_aeval_series_vanish {K : Type*} [Field K] {P : K[X]} (hP : P ≠ 0) {x0 : K} {s : PowerSeries K} {r m : ℕ} (h0 : PowerSeries.coeff 0 s = x0) (hlow : ∀ j < r, PowerSeries.coeff j (s - PowerSeries.C x0) = 0)
    (hr : PowerSeries.coeff r (s - PowerSeries.C x0) ≠ 0)
    (hvan : ∀ k < m, PowerSeries.coeff k (Polynomial.aeval s P) = 0) :
    m ≤ r * rootMultiplicity x0 P := by
  set μ := rootMultiplicity x0 P; obtain ⟨Q, hPQ, hQdvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP x0; have hQ0 : Q.eval x0 ≠ 0 := fun h => hQdvd (dvd_iff_isRoot.mpr h)
  let v : PowerSeries K := PowerSeries.mk fun n => PowerSeries.coeff (r + n) (s - PowerSeries.C x0)
  have hsv : s - PowerSeries.C x0 = PowerSeries.X ^ r * v := by
    apply PowerSeries.ext; intro n; by_cases hn : n < r
    · rw [hlow n hn, coeff_X_pow_mul_eq_zero hn]
    · conv_rhs => rw [show n = r + (n - r) by omega, coeff_X_pow_mul_add]
      simp [v, show r + (n - r) = n by omega]
  have hQ_c0 : ∀ Q0 : K[X], PowerSeries.coeff 0 (Polynomial.aeval s Q0) = Q0.eval x0 := fun Q0 => by
    induction Q0 using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 => simp [map_add, ih1, ih2]
    | monomial n c => rw [aeval_monomial, eval_monomial, PowerSeries.algebraMap_eq, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff, h0]
  have haev : Polynomial.aeval s P = PowerSeries.X ^ (r * μ) * (v ^ μ * Polynomial.aeval s Q) := by rw [hPQ, map_mul, map_pow, map_sub, aeval_X, aeval_C, PowerSeries.algebraMap_eq, hsv, mul_pow, ← pow_mul, mul_assoc]
  have hne : PowerSeries.coeff (r * μ) (Polynomial.aeval s P) ≠ 0 := by
    have hshift := coeff_X_pow_mul_add (r * μ) 0 (v ^ μ * Polynomial.aeval s Q); rw [add_zero] at hshift; rw [haev, hshift, coeff_mul_0, PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff, hQ_c0 Q]
    have hv0 : PowerSeries.coeff 0 v = PowerSeries.coeff r (s - PowerSeries.C x0) := by simp [v]
    rw [hv0]; exact mul_ne_zero (pow_ne_zero μ hr) hQ0
  by_contra hlt; exact hne (hvan (r * μ) (by omega))
section Divisibility
variable {K : Type*} [Field K]
lemma map_eval_aeval_fgX {h U V : K[X]} {x0 y0 : K} (hy : y0 ^ 2 = h.eval x0) (p : K[X]) : PowerSeries.map (evalRingHom x0 y0 hy) (Polynomial.aeval (fgX h U V) p) =
      Polynomial.aeval (PowerSeries.map (evalRingHom x0 y0 hy) (fgX h U V)) p := by
  induction p using Polynomial.induction_on' with
  | add p1 p2 ih1 ih2 => simp [map_add, ih1, ih2]
  | monomial n c => simp only [aeval_monomial, algebraMap_K_ps, map_mul, map_pow, PowerSeries.map_C, PowerSeries.algebraMap_eq]; congr 2; simp [evalRingHom]
lemma coeff_normPoly_aeval_map_fgX_eq_zero {h U V : K[X]} (h2 : (2 : K) ≠ 0) (hbez : U * h + V * derivative h = 1) {Φ : HypRing K h} {R : ℕ} {x0 y0 : K} (hy : y0 ^ 2 = h.eval x0) (hvan : ∀ y1 : K, ∀ hy1 : y1 ^ 2 = h.eval x0, ∀ k < R,
      evalRingHom x0 y1 hy1 (Delta h U V h2 hbez k Φ) = 0) :
    ∀ k < 2 * R, PowerSeries.coeff k (Polynomial.aeval (PowerSeries.map (evalRingHom x0 y0 hy) (fgX h U V)) (normPoly Φ)) = 0 := by
  let ev := evalRingHom x0 y0 hy; have hy' : (-y0) ^ 2 = h.eval x0 := by rw [neg_sq]; exact hy
  let ev' := evalRingHom x0 (-y0) hy'
  have hmap_conj : PowerSeries.map ev (conjNegZ (tau h U V h2 hbez Φ)) = negZ (PowerSeries.map ev' (tau h U V h2 hbez Φ)) := by
    apply PowerSeries.ext; intro n
    simp only [PowerSeries.coeff_map, coeff_conjNegZ, coeff_negZ, map_mul, map_pow, map_neg, map_one]; congr 1; exact (evalRingHom_neg_eq_comp_conj x0 y0 hy hy' _).symm
  intro k hk; rw [← map_eval_aeval_fgX, ← tau_mul_conjNegZ_tau h2 hbez, map_mul, hmap_conj, PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hsum := Finset.mem_antidiagonal.mp hp
  by_cases h1 : p.1 < R
  · rw [PowerSeries.coeff_map, show PowerSeries.coeff p.1 (tau h U V h2 hbez Φ) = Delta h U V h2 hbez p.1 Φ from rfl,
      hvan y0 hy p.1 h1, zero_mul]
  · rw [coeff_negZ, PowerSeries.coeff_map ev',
      show PowerSeries.coeff p.2 (tau h U V h2 hbez Φ) = Delta h U V h2 hbez p.2 Φ from rfl,
      hvan (-y0) hy' p.2 (by omega), mul_zero, mul_zero]
/-- **Headline Theorem (Section 4)**: At any non-Weierstrass point `(x0, y0)` (`y0 ≠ 0`),
`(X - C x0)^(2*R) ∣ normPoly Φ`. -/
theorem dvd_normPoly_of_y_ne_zero {h U V : K[X]} {g : ℕ} (hm : h.Monic) (hd : h.natDegree = 2 * g + 1) (h2 : (2 : K) ≠ 0) (hbez : U * h + V * derivative h = 1)
    {Φ : HypRing K h} (hΦ : Φ ≠ 0) {R : ℕ} {x0 y0 : K} (hy : y0 ^ 2 = h.eval x0) (hy0 : y0 ≠ 0)
    (hvan : ∀ y1 : K, ∀ hy1 : y1 ^ 2 = h.eval x0, ∀ k < R, evalRingHom x0 y1 hy1 (Delta h U V h2 hbez k Φ) = 0) :
    (Polynomial.X - Polynomial.C x0) ^ (2 * R) ∣ normPoly Φ := by
  have hNne := (natDegree_normPoly_eq_wdeg hm hd hΦ).1; set s := PowerSeries.map (evalRingHom x0 y0 hy) (fgX h U V); have h0 : PowerSeries.coeff 0 s = x0 := by simp [s, PowerSeries.coeff_map, flowX_zero, evalRingHom]
  have h1 : PowerSeries.coeff 1 (s - PowerSeries.C x0) ≠ 0 := by
    simp only [map_sub, PowerSeries.coeff_C, Nat.one_ne_zero, ↓reduceIte, sub_zero, s, PowerSeries.coeff_map, coeff_fgX, flowX_one, evalRingHom_apply, smul_A, smul_B, varY_A, varY_B, mul_zero, mul_one, eval_zero, eval_C, zero_add]
    exact mul_ne_zero h2 hy0
  have hlow : ∀ j < 1, PowerSeries.coeff j (s - PowerSeries.C x0) = 0 := fun j hj => by
    have hj0 : j = 0 := by omega
    rw [hj0, map_sub, h0, PowerSeries.coeff_C]; simp
  have hmult := le_rootMultiplicity_of_aeval_series_vanish hNne (r := 1) (m := 2 * R) h0 hlow h1 (coeff_normPoly_aeval_map_fgX_eq_zero h2 hbez hy hvan); rw [one_mul] at hmult
  exact dvd_trans (pow_dvd_pow _ hmult) (pow_rootMultiplicity_dvd (normPoly Φ) x0)
/-- **Headline Theorem (Section 4)**: At any Weierstrass root `h(x0) = 0` (`h` squarefree),
`(X - C x0)^R ∣ normPoly Φ` (using `x(z) = x0 + h'(x0) z^2 + O(z^3)` from `y(z)^2 = h(x(z))`). -/
theorem dvd_normPoly_of_y_eq_zero {h U V : K[X]} {g : ℕ} (hm : h.Monic) (hd : h.natDegree = 2 * g + 1) (h2 : (2 : K) ≠ 0) (hbez : U * h + V * derivative h = 1)
    {Φ : HypRing K h} (hΦ : Φ ≠ 0) {R : ℕ} (hsf : Squarefree h) {x0 : K} (hx0 : h.eval x0 = 0)
    (hvan : ∀ y1 : K, ∀ hy1 : y1 ^ 2 = h.eval x0, ∀ k < R, evalRingHom x0 y1 hy1 (Delta h U V h2 hbez k Φ) = 0) :
    (Polynomial.X - Polynomial.C x0) ^ R ∣ normPoly Φ := by
  have hy : (0 : K) ^ 2 = h.eval x0 := by rw [hx0]; simp
  have hNne := (natDegree_normPoly_eq_wdeg hm hd hΦ).1; set s := PowerSeries.map (evalRingHom x0 0 hy) (fgX h U V); set t := PowerSeries.map (evalRingHom x0 0 hy) (fgY h U V)
  have h0 : PowerSeries.coeff 0 s = x0 := by simp [s, PowerSeries.coeff_map, flowX_zero, evalRingHom]
  have h1 : PowerSeries.coeff 1 (s - PowerSeries.C x0) = 0 := by simp [s, PowerSeries.coeff_map, flowX_one, evalRingHom]
  have hs1 : PowerSeries.coeff 1 s = 0 := by simpa [PowerSeries.coeff_C] using h1
  have htsq : t ^ 2 = Polynomial.aeval s h := by have := congrArg (PowerSeries.map (evalRingHom x0 0 hy)) (fgY_sq_eq_eval_fgX h2 hbez); rwa [map_pow, map_eval_aeval_fgX] at this
  have h2_ne : PowerSeries.coeff 2 (s - PowerSeries.C x0) ≠ 0 := by
    have hderiv_ne : h.derivative.eval x0 ≠ 0 := deriv_eval_ne_zero_of_squarefree hsf hx0; let w : PowerSeries K := PowerSeries.mk fun n => PowerSeries.coeff (2 + n) s
    have hsw : s = PowerSeries.C x0 + PowerSeries.X ^ 2 * w := by
      apply PowerSeries.ext; intro n; match n with
      | 0 => simp [h0]
      | 1 => simp [hs1, coeff_X_pow_mul_eq_zero (by omega : 1 < 2)]
      | n + 2 => rw [map_add, PowerSeries.coeff_C, show (if n + 2 = 0 then x0 else 0) = 0 by simp, zero_add, show n + 2 = 2 + n by omega, coeff_X_pow_mul_add]; simp [w]
    obtain ⟨q, hq⟩ := aeval_add_eq_taylor h (PowerSeries.C x0) (PowerSeries.X ^ 2 * w)
    have haevC : ∀ p : K[X], Polynomial.aeval (PowerSeries.C x0) p = PowerSeries.C (p.eval x0) := fun p => by
      induction p using Polynomial.induction_on' with
      | add p1 p2 ih1 ih2 => simp [map_add, ih1, ih2]
      | monomial n c => simp [aeval_monomial, eval_monomial, PowerSeries.algebraMap_eq]
    have hc2_rhs : PowerSeries.coeff 2 (Polynomial.aeval s h) = h.derivative.eval x0 * PowerSeries.coeff 2 s := by
      conv_lhs => rw [hsw, hq]
      rw [map_add, map_add, haevC, haevC, hx0, map_zero, map_zero, zero_add]; have hq0 : PowerSeries.coeff 2 ((PowerSeries.X ^ 2 * w) ^ 2 * q) = 0 := by rw [mul_pow, ← pow_mul, mul_assoc]; exact coeff_X_pow_mul_eq_zero (by omega) _
      rw [hq0, add_zero, PowerSeries.coeff_C_mul]
      have hw0 : PowerSeries.coeff 2 (PowerSeries.X ^ 2 * w) = PowerSeries.coeff 2 s := by
        conv_lhs => rw [show (2 : ℕ) = 2 + 0 from rfl, coeff_X_pow_mul_add]
        simp [w]
      rw [hw0]
    have hc2_lhs : PowerSeries.coeff 2 (t ^ 2) = (h.derivative.eval x0) ^ 2 := by
      have ht0 : PowerSeries.coeff 0 t = 0 := by simp [t, PowerSeries.coeff_map, flowY_zero, evalRingHom]
      have ht1 : PowerSeries.coeff 1 t = h.derivative.eval x0 := by simp [t, PowerSeries.coeff_map, flowY_one, evalRingHom]
      rw [pow_two, coeff_mul_2, ht0, ht1]; ring
    have heq : (h.derivative.eval x0) ^ 2 = h.derivative.eval x0 * PowerSeries.coeff 2 s := by rw [← hc2_lhs, ← hc2_rhs, htsq]
    have hs2 : PowerSeries.coeff 2 s = h.derivative.eval x0 := mul_left_cancel₀ hderiv_ne (by rw [← heq, pow_two]); simp only [map_sub, PowerSeries.coeff_C, OfNat.ofNat_ne_zero, ↓reduceIte, sub_zero, hs2]; exact hderiv_ne
  have hlow : ∀ j < 2, PowerSeries.coeff j (s - PowerSeries.C x0) = 0 := fun j hj => by
    interval_cases j
    · rw [map_sub, h0, PowerSeries.coeff_C]; simp
    · exact h1
  have hmult := le_rootMultiplicity_of_aeval_series_vanish hNne (r := 2) (m := 2 * R) h0 hlow h2_ne (coeff_normPoly_aeval_map_fgX_eq_zero h2 hbez hy hvan)
  exact dvd_trans (pow_dvd_pow _ (by omega : R ≤ rootMultiplicity x0 (normPoly Φ))) (pow_rootMultiplicity_dvd (normPoly Φ) x0)
end Divisibility
lemma prod_linear_pow_dvd {K : Type*} [Field K] (s : Finset K) (m : K → ℕ) {P : K[X]} (hdvd : ∀ x ∈ s, (Polynomial.X - Polynomial.C x) ^ m x ∣ P) : (∏ x ∈ s, (Polynomial.X - Polynomial.C x) ^ m x) ∣ P := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop : IsCoprime ((Polynomial.X - Polynomial.C a) ^ m a) (∏ x ∈ s, (Polynomial.X - Polynomial.C x) ^ m x) := by
      refine IsCoprime.prod_right fun x hx => ?_
      have hne : x - a ≠ 0 := sub_ne_zero.mpr (fun h => ha (h ▸ hx))
      have hlin : IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X - Polynomial.C x) := ⟨Polynomial.C (x - a)⁻¹, -Polynomial.C (x - a)⁻¹, by
          have : Polynomial.C (x - a)⁻¹ * (Polynomial.X - Polynomial.C a) + -Polynomial.C (x - a)⁻¹ * (Polynomial.X - Polynomial.C x) = Polynomial.C ((x - a)⁻¹ * (x - a)) := by simp [map_mul, map_sub]; ring
          rw [this, inv_mul_cancel₀ hne, map_one]⟩
      exact hlin.pow_left.pow_right
    exact hcop.mul_dvd (hdvd a (Finset.mem_insert_self a s)) (ih fun x hx => hdvd x (Finset.mem_insert_of_mem hx))
/-- **Headline Theorem (Section 4)**: One-sided universal odd-characteristic Bezout-Stepanov
upper bound for all genera `g ≥ 1`. -/
theorem bezout_stepanov_upper {K : Type*} [Field K] [Fintype K] (h2 : (2 : K) ≠ 0) {h : K[X]} {g R : ℕ} (hm : h.Monic) (hd : h.natDegree = 2 * g + 1) (hsf : Squarefree h) (hp : StepanovParams (Fintype.card K) g R) :
    R * N_aff h ≤ (R + g) * Fintype.card K + g * R ^ 2 + (g - 1) * R + (2 * g - 1) * (g - 1) ∧
    (R : ℤ) * S_P h ≤ ((g * Fintype.card K + g * R ^ 2 + (g - 1) * R + (2 * g - 1) * (g - 1) : ℕ) : ℤ) := by
  set q := Fintype.card K; obtain ⟨U, V, hbez⟩ := isCoprime_derivative_of_squarefree hsf; obtain ⟨Φ, hΦ_ne, hΦ_wdeg, hΦ_van⟩ := exists_nonzero_aux_poly hm hd h2 hbez hp
  let mult : K → ℕ := fun x => if h.eval x = 0 then R else if IsSquare (h.eval x) then 2 * R else 0
  have hdvd : (∏ x : K, (Polynomial.X - Polynomial.C x) ^ mult x) ∣ normPoly Φ := by
    refine prod_linear_pow_dvd Finset.univ mult fun x _ => ?_
    dsimp only [mult]; split_ifs with h0 hsq
    · exact dvd_normPoly_of_y_eq_zero hm hd h2 hbez hΦ_ne hsf h0 (fun y1 hy1 k hk => hΦ_van x y1 hy1 k hk)
    · rcases hsq with ⟨y0, hy0⟩; exact dvd_normPoly_of_y_ne_zero hm hd h2 hbez hΦ_ne (by rw [pow_two, hy0]) (fun h' => h0 (by rw [hy0, h', mul_zero])) (fun y1 hy1 k hk => hΦ_van x y1 hy1 k hk)
    · simp
  have hN := natDegree_normPoly_eq_wdeg hm hd hΦ_ne; have hdeg_le := natDegree_le_of_dvd hdvd hN.1
  have hdeg_prod : (∏ x : K, (Polynomial.X - Polynomial.C x) ^ mult x).natDegree = ∑ x : K, mult x := by
    rw [natDegree_prod _ _ fun x _ => pow_ne_zero _ (X_sub_C_ne_zero x)]; exact Finset.sum_congr rfl fun x _ => by rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have hsum_mult : ∑ x : K, mult x = R * N_aff h := by
    have hna := N_aff_eq_card_add_S_P h2 h
    have hz : ((∑ x : K, mult x : ℕ) : ℤ) = (R : ℤ) * ((q : ℤ) + S_P h) := by
      rw [Nat.cast_sum, S_P, show (q : ℤ) = ∑ _x : K, (1 : ℤ) by simp [q], ← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by dsimp only [mult, quadChar]; split_ifs <;> push_cast <;> ring
    rw [← hna] at hz; exact_mod_cast hz
  have hRN : R * N_aff h ≤ (R + g) * q + g * R ^ 2 + (g - 1) * R + (2 * g - 1) * (g - 1) := by rw [← hsum_mult, ← hdeg_prod]; exact le_trans hdeg_le (hN.2 ▸ hΦ_wdeg)
  refine ⟨hRN, ?_⟩
  have hna := N_aff_eq_card_add_S_P h2 h; have hRN_z : (R : ℤ) * ((q : ℤ) + S_P h) ≤ (((R + g) * q + g * R ^ 2 + (g - 1) * R + (2 * g - 1) * (g - 1) : ℕ) : ℤ) := by rw [← hna]; exact_mod_cast hRN
  push_cast at hRN_z ⊢; linarith
lemma exists_nonsquare {K : Type*} [Field K] [Fintype K] (h2 : (2 : K) ≠ 0) : ∃ ν : K, ν ≠ 0 ∧ ¬ IsSquare ν := by
  set q := Fintype.card K; have hq3 : 3 ≤ q := by rcases card_odd_of_two_ne_zero (K := K) h2 with ⟨k, hk⟩; have := Fintype.one_lt_card (α := K); omega
  let P : K[X] := Polynomial.X ^ (q / 2) - 1
  have hP_ne : P ≠ 0 := fun h0 => by
    have := congrArg (fun p : K[X] => p.coeff (q / 2)) h0
    rw [coeff_zero, show P.coeff (q / 2) = 1 from by
      simp [P, coeff_X_pow, coeff_one, show q / 2 ≠ 0 by omega]] at this
    exact one_ne_zero this
  have hP_deg : P.natDegree ≤ q / 2 := le_trans (natDegree_sub_le _ _) (max_le (by rw [natDegree_X_pow]) (by simp))
  have hlt : P.roots.toFinset.card < (Finset.univ.erase (0 : K)).card := by have h1 := Multiset.toFinset_card_le P.roots; have h2' := card_roots' P; rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
  obtain ⟨ν, hν_mem, hν_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt; have hν0 : ν ≠ 0 := (Finset.mem_erase.mp hν_mem).1
  refine ⟨ν, hν0, ?_⟩
  rw [FiniteField.isSquare_iff (ringChar_ne_two h2) hν0]; intro hpow; apply hν_not; rw [Multiset.mem_toFinset, mem_roots hP_ne, IsRoot.def]; simp only [P, eval_sub, eval_pow, eval_X, eval_one]; exact sub_eq_zero.mpr hpow
def polyScaleEquiv {K : Type*} [Field K] {c : K} (hc : c ≠ 0) : K[X] ≃+* K[X] where
  toFun p := Polynomial.aeval (Polynomial.C c * Polynomial.X) p
  invFun p := Polynomial.aeval (Polynomial.C c⁻¹ * Polynomial.X) p
  left_inv p := by
    induction p using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 => simp [map_add, ih1, ih2]
    | monomial n a => simp only [aeval_monomial, algebraMap_eq, map_mul, map_pow, aeval_C, aeval_X]; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul, C_mul_X_pow_eq_monomial]
  right_inv p := by
    induction p using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 => simp [map_add, ih1, ih2]
    | monomial n a => simp only [aeval_monomial, algebraMap_eq, map_mul, map_pow, aeval_C, aeval_X]; rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul, C_mul_X_pow_eq_monomial]
  map_mul' p q := map_mul _ p q
  map_add' p q := map_add _ p q
lemma polyScaleEquiv_coeff {K : Type*} [Field K] {c : K} (hc : c ≠ 0) (p : K[X]) (i : ℕ) : (polyScaleEquiv hc p).coeff i = c ^ i * p.coeff i := by
  induction p using Polynomial.induction_on' with
  | add p1 p2 ih1 ih2 => simp [map_add, ih1, ih2, mul_add]
  | monomial n a =>
    change (Polynomial.aeval (Polynomial.C c * Polynomial.X) (Polynomial.monomial n a)).coeff i = _; rw [aeval_monomial, algebraMap_eq, mul_pow, ← map_pow, ← mul_assoc, ← map_mul, coeff_C_mul, coeff_X_pow, coeff_monomial]
    by_cases hni : n = i; · subst hni; simp [mul_comm]
    · simp [Ne.symm hni]
lemma polyScaleEquiv_eval {K : Type*} [Field K] {c : K} (hc : c ≠ 0) (p : K[X]) (x : K) : (polyScaleEquiv hc p).eval x = p.eval (c * x) := by
  induction p using Polynomial.induction_on' with
  | add p1 p2 ih1 ih2 => simp [map_add, ih1, ih2]
  | monomial n a => change (Polynomial.aeval (Polynomial.C c * Polynomial.X) (Polynomial.monomial n a)).eval x = _; simp [aeval_monomial, algebraMap_eq, eval_monomial]
/-- **Headline Theorem (Section 4)**: Two-sided Bezout-Stepanov hyperelliptic bound via
general odd-degree quadratic twist `ν^(2*g+1) * h(t / ν)`. -/
theorem bezout_stepanov_abs {K : Type*} [Field K] [Fintype K] (h2 : (2 : K) ≠ 0) {h : K[X]} {g R : ℕ} (hm : h.Monic) (hd : h.natDegree = 2 * g + 1) (hsf : Squarefree h) (hp : StepanovParams (Fintype.card K) g R) : (R : ℤ) * |S_P h| ≤
      ((g * Fintype.card K + g * R ^ 2 + (g - 1) * R + (2 * g - 1) * (g - 1) : ℕ) : ℤ) := by
  have hup := (bezout_stepanov_upper h2 hm hd hsf hp).2; obtain ⟨ν, hν0, hν_nsq⟩ := exists_nonsquare (K := K) h2; let φ := polyScaleEquiv (inv_ne_zero hν0); let htw : K[X] := Polynomial.C (ν ^ (2 * g + 1)) * φ h
  have htw_coeff : ∀ i, htw.coeff i = ν ^ (2 * g + 1) * (ν⁻¹ ^ i * h.coeff i) := fun i => by simp only [htw, coeff_C_mul, φ, polyScaleEquiv_coeff]
  have htw_deg : htw.natDegree = 2 * g + 1 := by
    apply le_antisymm
    · refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
      rw [htw_coeff, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, mul_zero]
    · refine le_natDegree_of_ne_zero ?_
      rw [htw_coeff, ← hd, show h.coeff h.natDegree = h.leadingCoeff from rfl, hm.leadingCoeff, mul_one, ← mul_pow, mul_inv_cancel₀ hν0, one_pow]; exact one_ne_zero
  have htw_monic : htw.Monic := by rw [Monic, leadingCoeff, htw_deg, htw_coeff, ← hd, show h.coeff h.natDegree = h.leadingCoeff from rfl, hm.leadingCoeff, mul_one, ← mul_pow, mul_inv_cancel₀ hν0, one_pow]
  have htw_sf : Squarefree htw := by
    intro p ⟨q, hq⟩
    have hp' : φ.symm p * φ.symm p ∣ h := by
      have h1 := congrArg φ.symm hq; have hC : φ.symm (Polynomial.C (ν ^ (2 * g + 1))) = Polynomial.C (ν ^ (2 * g + 1)) := by simp [φ, polyScaleEquiv]
      rw [show htw = Polynomial.C (ν ^ (2 * g + 1)) * φ h from rfl, map_mul, hC, RingEquiv.symm_apply_apply, map_mul, map_mul] at h1
      refine ⟨Polynomial.C (ν ^ (2 * g + 1))⁻¹ * φ.symm q, ?_⟩
      have h2' := congrArg (Polynomial.C (ν ^ (2 * g + 1))⁻¹ * ·) h1; rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hν0), map_one, one_mul] at h2'; rw [h2']; ring
    have hu := (hsf (φ.symm p) hp').map φ.toMonoidHom; simpa using hu
  have hS_tw : S_P htw = -S_P h := by
    unfold S_P; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun x _ => ν⁻¹ * x) (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ heq => mul_left_cancel₀ (inv_ne_zero hν0) heq) (fun x _ => ⟨ν * x, Finset.mem_univ _, by simp [hν0]⟩) (fun x _ => ?_)
    have hev : htw.eval x = (ν ^ g) ^ 2 * (ν * h.eval (ν⁻¹ * x)) := by simp only [htw, eval_mul, eval_C, φ, polyScaleEquiv_eval]; ring
    rw [hev, quadChar_sq_mul h2 (pow_ne_zero g hν0), quadChar_mul h2]; simp only [quadChar, hν0, hν_nsq, ↓reduceIte]; split_ifs <;> ring
  have hlo := (bezout_stepanov_upper h2 htw_monic htw_deg htw_sf hp).2; rw [hS_tw, mul_neg] at hlo
  rcases le_or_gt 0 (S_P h) with hpos | hneg
  · rwa [abs_of_nonneg hpos]
  · rw [abs_of_neg hneg]; linarith
lemma bezout_stepanov_sqrt_core {q g R C : ℕ} (hg : 1 ≤ g) (hR : 2 ≤ R) (hlo : R ^ 2 + R + 2 * g ≤ q) (hhi : q ≤ R ^ 2 + 3 * R + 2 * g + 1) {M : ℤ} (hM : (R : ℤ) * M ≤ ((g * q + g * R ^ 2 + (g - 1) * R + (2 * g - 1) * (g - 1) : ℕ) : ℤ))
    (hpoly : ∀ t : ℤ, (R : ℤ) + 2 * g ≤ t → t ≤ 3 * (R : ℤ) + 2 * g + 1 → ((g : ℤ) * t - (((C : ℤ) - g + 1) * R - (2 * g - 1) * (g - 1))) ^ 2 ≤ 4 * (g : ℤ) * (((C : ℤ) - g + 1) * R - (2 * g - 1) * (g - 1)) * (R : ℤ) ^ 2) :
    M ≤ (Nat.sqrt (4 * g ^ 2 * q) + C : ℕ) := by
  by_cases hleC : M ≤ (C : ℤ); · push_cast; linarith
  set m : ℕ := (M - C).toNat; have hm_eq : (m : ℤ) = M - C := Int.toNat_of_nonneg (by omega)
  have hRm : (R : ℤ) * m ≤ (g : ℤ) * q + g * R ^ 2 - (((C : ℤ) - g + 1) * R - (2 * g - 1) * (g - 1)) := by rw [hm_eq]; zify [hg, show 1 ≤ 2 * g by omega] at hM; linarith
  set t : ℤ := (q : ℤ) - (R : ℤ) ^ 2; set β : ℤ := ((C : ℤ) - g + 1) * R - (2 * g - 1) * (g - 1); have hlo_z : (R : ℤ) ^ 2 + R + 2 * g ≤ q := by exact_mod_cast hlo
  have hhi_z : (q : ℤ) ≤ (R : ℤ) ^ 2 + 3 * R + 2 * g + 1 := by exact_mod_cast hhi
  have ht_lo : (R : ℤ) + 2 * g ≤ t := by dsimp only [t]; linarith
  have ht_hi : t ≤ 3 * (R : ℤ) + 2 * g + 1 := by dsimp only [t]; linarith
  have hident : ((g : ℤ) * q + g * R ^ 2 - β) ^ 2 - 4 * g ^ 2 * q * R ^ 2 = (g * t - β) ^ 2 - 4 * g * β * R ^ 2 := by dsimp only [t]; ring
  have hsq_z : ((R : ℤ) * m) ^ 2 ≤ 4 * (g : ℤ) ^ 2 * q * R ^ 2 := by
    have hnonneg : 0 ≤ (R : ℤ) * m := by positivity
    have hle1 : ((R : ℤ) * m) ^ 2 ≤ ((g : ℤ) * q + g * R ^ 2 - β) ^ 2 := pow_le_pow_left₀ hnonneg hRm 2
    have hle2 : ((g : ℤ) * q + g * R ^ 2 - β) ^ 2 ≤ 4 * (g : ℤ) ^ 2 * q * R ^ 2 := by have := hpoly t ht_lo ht_hi; linarith
    exact le_trans hle1 hle2
  have hm_sq : m ^ 2 ≤ 4 * g ^ 2 * q := by
    have h1 : (m : ℤ) ^ 2 * (R : ℤ) ^ 2 ≤ (4 * (g : ℤ) ^ 2 * q) * (R : ℤ) ^ 2 := by linarith
    have h2' : (m : ℤ) ^ 2 ≤ 4 * (g : ℤ) ^ 2 * q := le_of_mul_le_mul_right h1 (by positivity)
    exact_mod_cast h2'
  have hmsqrt : m ≤ Nat.sqrt (4 * g ^ 2 * q) := Nat.le_sqrt'.mpr hm_sq; push_cast; omega
lemma poly_bound_allq {g R : ℕ} (hg : 1 ≤ g) (hR : 2 * g ≤ R) (t : ℤ) (hlo : (R : ℤ) + 2 * g ≤ t) (hhi : t ≤ 3 * (R : ℤ) + 2 * g + 1) : ((g : ℤ) * t - (((2 * g : ℕ) - g + 1 : ℤ) * R - (2 * g - 1) * (g - 1))) ^ 2 ≤
      4 * (g : ℤ) * (((2 * g : ℕ) - g + 1 : ℤ) * R - (2 * g - 1) * (g - 1)) * (R : ℤ) ^ 2 := by
  set e : ℤ := (g : ℤ) - 1; set d : ℤ := (R : ℤ) - 2 * g; have he : 0 ≤ e := by omega
  have hd : 0 ≤ d := by omega
  set β : ℤ := ((2 * g : ℕ) - g + 1 : ℤ) * R - (2 * g - 1) * (g - 1)
  have hU : 4 * (g : ℤ) * β * (R : ℤ) ^ 2 - ((g : ℤ) * (3 * R + 2 * g + 1) - β) ^ 2 ≥ 0 := by
    have hid : 4 * (g : ℤ) * β * (R : ℤ) ^ 2 - ((g : ℤ) * (3 * R + 2 * g + 1) - β) ^ 2 = 39 + 152 * e + 208 * e ^ 2 + 112 * e ^ 3 + 16 * e ^ 4 + (86 + 276 * e + 304 * e ^ 2 + 128 * e ^ 3 + 16 * e ^ 4) * d +
        (47 + 112 * e + 80 * e ^ 2 + 16 * e ^ 3) * d ^ 2 +
        (8 + 12 * e + 4 * e ^ 2) * d ^ 3 := by
      dsimp only [β, e, d]; push_cast; ring
    rw [hid]; positivity
  have hL : 4 * (g : ℤ) * β * (R : ℤ) ^ 2 - ((g : ℤ) * (R + 2 * g) - β) ^ 2 ≥ 0 := by
    have hid : 4 * (g : ℤ) * β * (R : ℤ) ^ 2 - ((g : ℤ) * (R + 2 * g) - β) ^ 2 = 64 + 272 * e + 423 * e ^ 2 + 280 * e ^ 3 + 64 * e ^ 4 + (96 + 326 * e + 376 * e ^ 2 + 160 * e ^ 3 + 16 * e ^ 4) * d +
        (47 + 116 * e + 84 * e ^ 2 + 16 * e ^ 3) * d ^ 2 +
        (8 + 12 * e + 4 * e ^ 2) * d ^ 3 := by
      dsimp only [β, e, d]; push_cast; ring
    rw [hid]; positivity
  have hmono_lo : (g : ℤ) * (R + 2 * g) - β ≤ (g : ℤ) * t - β := by nlinarith
  have hmono_hi : (g : ℤ) * t - β ≤ (g : ℤ) * (3 * R + 2 * g + 1) - β := by nlinarith
  rcases le_total ((g : ℤ) * t - β) 0 with hneg | hpos <;> nlinarith
lemma poly_bound_asym {g R : ℕ} (hg : 1 ≤ g) (hR : 2 * g ^ 2 + 1 ≤ R) (t : ℤ) (hlo : (R : ℤ) + 2 * g ≤ t) (hhi : t ≤ 3 * (R : ℤ) + 2 * g + 1) : ((g : ℤ) * t - (((g : ℕ) - g + 1 : ℤ) * R - (2 * g - 1) * (g - 1))) ^ 2 ≤
      4 * (g : ℤ) * (((g : ℕ) - g + 1 : ℤ) * R - (2 * g - 1) * (g - 1)) * (R : ℤ) ^ 2 := by
  set e : ℤ := (g : ℤ) - 1; set d : ℤ := (R : ℤ) - (2 * g ^ 2 + 1); have he : 0 ≤ e := by omega
  have hd : 0 ≤ d := by
    have hRz : 2 * (g : ℤ) ^ 2 + 1 ≤ R := by exact_mod_cast hR
    dsimp only [d]; linarith
  set β : ℤ := ((g : ℕ) - g + 1 : ℤ) * R - (2 * g - 1) * (g - 1)
  have hU : 4 * (g : ℤ) * β * (R : ℤ) ^ 2 - ((g : ℤ) * (3 * R + 2 * g + 1) - β) ^ 2 ≥ 0 := by
    have hid : 4 * (g : ℤ) * β * (R : ℤ) ^ 2 - ((g : ℤ) * (3 * R + 2 * g + 1) - β) ^ 2 = 27 + 90 * e + 131 * e ^ 2 + 124 * e ^ 3 + 92 * e ^ 4 + 48 * e ^ 5 + 12 * e ^ 6 +
        (72 + 226 * e + 302 * e ^ 2 + 224 * e ^ 3 + 92 * e ^ 4 + 16 * e ^ 5) * d +
        (32 + 68 * e + 51 * e ^ 2 + 16 * e ^ 3) * d ^ 2 +
        (4 + 4 * e) * d ^ 3 := by
      dsimp only [β, e, d]; ring
    rw [hid]; positivity
  have hL : 4 * (g : ℤ) * β * (R : ℤ) ^ 2 - ((g : ℤ) * (R + 2 * g) - β) ^ 2 ≥ 0 := by
    have hid : 4 * (g : ℤ) * β * (R : ℤ) ^ 2 - ((g : ℤ) * (R + 2 * g) - β) ^ 2 = 104 + 472 * e + 924 * e ^ 2 + 1016 * e ^ 3 + 672 * e ^ 4 + 256 * e ^ 5 + 44 * e ^ 6 +
        (108 + 368 * e + 504 * e ^ 2 + 352 * e ^ 3 + 124 * e ^ 4 + 16 * e ^ 5) * d +
        (36 + 80 * e + 59 * e ^ 2 + 16 * e ^ 3) * d ^ 2 +
        (4 + 4 * e) * d ^ 3 := by
      dsimp only [β, e, d]; ring
    rw [hid]; positivity
  have hmono_lo : (g : ℤ) * (R + 2 * g) - β ≤ (g : ℤ) * t - β := by nlinarith
  have hmono_hi : (g : ℤ) * t - β ≤ (g : ℤ) * (3 * R + 2 * g + 1) - β := by nlinarith
  rcases le_total ((g : ℤ) * t - β) 0 with hneg | hpos <;> nlinarith
/-- **Headline Theorem (Section 4)**: Universal odd-characteristic hyperelliptic Weil bound
for ALL `(2 : K) ≠ 0`, ALL genera `g ≥ 1`, and ALL `q = p^d` (`d ≥ 1`):
(1) trivial bound `|S_P h| ≤ q`;
(2) unconditional all-`q` bound `|S_P h| ≤ Nat.sqrt (4 * g^2 * q) + 2 * g`;
(3) asymptotic bound `|S_P h| ≤ Nat.sqrt (4 * g^2 * q) + g` for `q ≥ (2 * g^2 + 2)^2`;
(4) exact `(g - 1)`-gap square-field bound `|S_P h| ≤ 2 * g * s + (g - 1)` for `q = s^2`, `s ≥ 2*g^2 - 2*g + 3`. -/
theorem universal_hyperelliptic_weil_bound {K : Type*} [Field K] [Fintype K] (h2 : (2 : K) ≠ 0) {h : K[X]} {g : ℕ} (hg : 1 ≤ g) (hm : h.Monic) (hd : h.natDegree = 2 * g + 1) (hsf : Squarefree h) :
    |S_P h| ≤ (Fintype.card K : ℤ) ∧
    |S_P h| ≤ (Nat.sqrt (4 * g ^ 2 * Fintype.card K) + 2 * g : ℕ) ∧
    ((2 * g ^ 2 + 2) ^ 2 ≤ Fintype.card K →
      |S_P h| ≤ (Nat.sqrt (4 * g ^ 2 * Fintype.card K) + g : ℕ)) ∧
    (∀ s : ℕ, Fintype.card K = s ^ 2 → 2 * g ^ 2 - 2 * g + 3 ≤ s →
      |S_P h| ≤ (2 * g * s + (g - 1) : ℕ)) := by
  set q := Fintype.card K
  have htriv : |S_P h| ≤ (q : ℤ) := by unfold S_P; exact le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (Finset.sum_le_sum (g := fun _ => (1 : ℤ)) fun x _ => by unfold quadChar; split_ifs <;> norm_num) (by simp [q]))
  have hmk_params : ∀ R : ℕ, 2 * g ≤ R → R ^ 2 + R + 2 * g ≤ q → q ≤ R ^ 2 + 3 * R + 2 * g + 1 → StepanovParams q g R := fun R hR2g hlo hhi => by
    refine ⟨hg, by omega, hlo, ?_, ?_⟩
    · have : 2 * g ≤ R ^ 2 := by nlinarith
      omega
    · have hdiff : (g - 1) * (R ^ 2 + 3 * R + 2 * g + 1) + (2 * g - 1) ≤
        g * R ^ 2 + (g - 1) * R + (2 * g - 1) * (g - 1) := by
        zify [hg, show 1 ≤ 2 * g by omega]; have hR_z : (2 * g : ℤ) ≤ R := by exact_mod_cast hR2g
        nlinarith
      have hmul : (g - 1) * q ≤ (g - 1) * (R ^ 2 + 3 * R + 2 * g + 1) := Nat.mul_le_mul_left _ hhi; omega
  have hall : |S_P h| ≤ (Nat.sqrt (4 * g ^ 2 * q) + 2 * g : ℕ) := by
    by_cases hsmall : q ≤ 4 * g ^ 2 + 4 * g - 1
    · have hqle : q ≤ Nat.sqrt (4 * g ^ 2 * q) + 2 * g := by
        by_cases hq2g : q ≤ 2 * g; · omega
        have hsq : (q - 2 * g) ^ 2 ≤ 4 * g ^ 2 * q := by
          zify [show 2 * g ≤ q by omega]; have : (q : ℤ) ≤ 4 * (g : ℤ) ^ 2 + 4 * g - 1 := by zify [show 1 ≤ 4 * g ^ 2 + 4 * g by nlinarith] at hsmall; exact hsmall
          nlinarith
        have := Nat.le_sqrt'.mpr hsq; omega
      exact le_trans htriv (by exact_mod_cast hqle)
    · have hqge : 4 * g ^ 2 + 4 * g ≤ q := by omega
      set s0 := Nat.sqrt (4 * q - 8 * g + 1); set R := (s0 - 1) / 2
      have hs0_ge : 4 * g + 1 ≤ s0 := Nat.le_sqrt'.mpr (by
        zify [show 8 * g ≤ 4 * q by nlinarith]; nlinarith)
      have hR2g : 2 * g ≤ R := by omega
      have hs0_sq : s0 ^ 2 ≤ 4 * q - 8 * g + 1 := Nat.sqrt_le' _; have hs0_lt : 4 * q - 8 * g + 1 < (s0 + 1) ^ 2 := Nat.lt_succ_sqrt' _
      have hlo : R ^ 2 + R + 2 * g ≤ q := by
        have h2 : (2 * R + 1) ^ 2 ≤ 4 * q - 8 * g + 1 := le_trans (Nat.pow_le_pow_left (by omega) 2) hs0_sq; have h3 : (2 * R + 1) ^ 2 = 4 * R ^ 2 + 4 * R + 1 := by ring
        omega
      have hhi : q ≤ R ^ 2 + 3 * R + 2 * g + 1 := by
        have h2 : 4 * q - 8 * g + 1 < (2 * R + 3) ^ 2 := lt_of_lt_of_le hs0_lt (Nat.pow_le_pow_left (by omega) 2); have h3 : (2 * R + 3) ^ 2 = 4 * R ^ 2 + 12 * R + 9 := by ring
        omega
      have hstep := bezout_stepanov_abs h2 hm hd hsf (hmk_params R hR2g hlo hhi); exact bezout_stepanov_sqrt_core hg (by omega) hlo hhi hstep (poly_bound_allq hg hR2g)
  have hasym : (2 * g ^ 2 + 2) ^ 2 ≤ q → |S_P h| ≤ (Nat.sqrt (4 * g ^ 2 * q) + g : ℕ) := fun hq_big => by
    set s0 := Nat.sqrt (4 * q - 8 * g + 1); set R := (s0 - 1) / 2
    have hs0_ge : 4 * g ^ 2 + 3 ≤ s0 := Nat.le_sqrt'.mpr (by
      have h1 : (4 * g ^ 2 + 3) ^ 2 ≤ 4 * (2 * g ^ 2 + 2) ^ 2 - 8 * g + 1 := by zify [show 8 * g ≤ 4 * (2 * g ^ 2 + 2) ^ 2 by nlinarith]; nlinarith
      have h2' : 4 * (2 * g ^ 2 + 2) ^ 2 - 8 * g + 1 ≤ 4 * q - 8 * g + 1 := by omega
      exact le_trans h1 h2')
    have hRbig : 2 * g ^ 2 + 1 ≤ R := by omega
    have hR2g : 2 * g ≤ R := by nlinarith
    have hs0_sq : s0 ^ 2 ≤ 4 * q - 8 * g + 1 := Nat.sqrt_le' _; have hs0_lt : 4 * q - 8 * g + 1 < (s0 + 1) ^ 2 := Nat.lt_succ_sqrt' _
    have hlo : R ^ 2 + R + 2 * g ≤ q := by
      have h2 : (2 * R + 1) ^ 2 ≤ 4 * q - 8 * g + 1 := le_trans (Nat.pow_le_pow_left (by omega) 2) hs0_sq; have h3 : (2 * R + 1) ^ 2 = 4 * R ^ 2 + 4 * R + 1 := by ring
      omega
    have hhi : q ≤ R ^ 2 + 3 * R + 2 * g + 1 := by
      have h2 : 4 * q - 8 * g + 1 < (2 * R + 3) ^ 2 := lt_of_lt_of_le hs0_lt (Nat.pow_le_pow_left (by omega) 2); have h3 : (2 * R + 3) ^ 2 = 4 * R ^ 2 + 12 * R + 9 := by ring
      omega
    have hstep := bezout_stepanov_abs h2 hm hd hsf (hmk_params R hR2g hlo hhi); exact bezout_stepanov_sqrt_core hg (by omega) hlo hhi hstep (poly_bound_asym hg hRbig)
  have hsq_bnd : ∀ s : ℕ, q = s ^ 2 → 2 * g ^ 2 - 2 * g + 3 ≤ s →
      |S_P h| ≤ (2 * g * s + (g - 1) : ℕ) := fun s hs hs_ge => by
    have hs3 : 3 ≤ s := by
      have hgg : 2 * g ≤ 2 * g ^ 2 := by nlinarith
      omega
    set R := s - 1; have hR_z : (R : ℤ) = (s : ℤ) - 1 := by omega
    have hpar : StepanovParams q g R := by
      refine ⟨hg, by omega, ?_, ?_, ?_⟩
      · rw [hs]; zify [show 1 ≤ s by omega]; rw [hR_z]
        have : (2 * g : ℤ) ≤ s := by zify [show 2 * g ≤ 2 * g ^ 2 by nlinarith] at hs_ge; nlinarith
        nlinarith
      · rw [hs]; zify [show 1 ≤ R + 4 * g by omega]; rw [hR_z]
        have : (2 * g : ℤ) ≤ s := by zify [show 2 * g ≤ 2 * g ^ 2 by nlinarith] at hs_ge; nlinarith
        nlinarith
      · rw [hs]; zify [hg, show 1 ≤ 2 * g by omega]; rw [hR_z]
        have hs_z : 2 * (g : ℤ) ^ 2 - 2 * g + 3 ≤ s := by zify [show 2 * g ≤ 2 * g ^ 2 by nlinarith] at hs_ge; exact hs_ge
        nlinarith
    have hstep := bezout_stepanov_abs h2 hm hd hsf hpar; have hrem_lt : (2 * g ^ 2 - 2 * g + 1 : ℤ) < R := by rw [hR_z]; zify [show 2 * g ≤ 2 * g ^ 2 by nlinarith] at hs_ge; linarith
    have hid : ((g * q + g * R ^ 2 + (g - 1) * R + (2 * g - 1) * (g - 1) : ℕ) : ℤ) = (R : ℤ) * ((2 * g * s + (g - 1) : ℕ) : ℤ) + (2 * (g : ℤ) ^ 2 - 2 * g + 1) := by rw [hs]; zify [hg, show 1 ≤ 2 * g by omega]; rw [hR_z]; ring
    rw [hid] at hstep
    by_contra hgt; have hge : ((2 * g * s + (g - 1) : ℕ) : ℤ) + 1 ≤ |S_P h| := by omega
    nlinarith
  exact ⟨htriv, hall, hasym, hsq_bnd⟩
/-- **Headline Theorem (Section 4)**: General even-degree (`2*g + 2 → 2*g + 1`) Mobius bridge
for ALL odd characteristics `(2 : K) ≠ 0` and ALL genera `g ≥ 1`. -/
theorem even_degree_mobius_bridge {K : Type*} [Field K] [Fintype K] (h2 : (2 : K) ≠ 0) {g : ℕ} (hg : 1 ≤ g) (b : Fin (2 * g + 2) → K) (hb : Function.Injective b) : let f : K[X] := ∏ i : Fin (2 * g + 2), (Polynomial.X + Polynomial.C (b i))
    let bLast : K := b (Fin.last (2 * g + 1)); let d : Fin (2 * g + 1) → K := fun i => b (Fin.castSucc i) - bLast; let Dprod : K := ∏ i : Fin (2 * g + 1), d i
    let h : K[X] := ∏ i : Fin (2 * g + 1), (Polynomial.X + Polynomial.C (Dprod * (d i)⁻¹))
    h.Monic ∧ h.natDegree = 2 * g + 1 ∧ Squarefree h ∧
    S_P f + 1 = S_P h ∧
    |S_P f + 1| ≤ (Nat.sqrt (4 * g ^ 2 * Fintype.card K) + 2 * g : ℕ) ∧
    |S_P f| ≤ (Nat.sqrt (4 * g ^ 2 * Fintype.card K) + 2 * g + 1 : ℕ) ∧
    ((2 * g ^ 2 + 2) ^ 2 ≤ Fintype.card K →
      |S_P f + 1| ≤ (Nat.sqrt (4 * g ^ 2 * Fintype.card K) + g : ℕ)) ∧
    (∀ s : ℕ, Fintype.card K = s ^ 2 → 2 * g ^ 2 - 2 * g + 3 ≤ s →
      |S_P f + 1| ≤ (2 * g * s + (g - 1) : ℕ)) := by
  intro f bLast d Dprod h; have hd_ne : ∀ i : Fin (2 * g + 1), d i ≠ 0 := fun i => sub_ne_zero.mpr (fun heq => Fin.castSucc_ne_last i (hb heq)); have hD_ne : Dprod ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hd_ne i
  have hm : h.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_add_C _
  have hdeg : h.natDegree = 2 * g + 1 := by rw [natDegree_prod _ _ fun _ _ => X_add_C_ne_zero _]; exact (Finset.sum_congr rfl fun _ _ => natDegree_X_add_C _).trans (by simp)
  have hsf : Squarefree h := by
    have hcop_lin : ∀ {u v : K}, u ≠ v → IsCoprime (Polynomial.X + Polynomial.C u) (Polynomial.X + Polynomial.C v) := fun {u v} huv => ⟨Polynomial.C (u - v)⁻¹, -Polynomial.C (u - v)⁻¹, by
        have : Polynomial.C (u - v)⁻¹ * (Polynomial.X + Polynomial.C u) + -Polynomial.C (u - v)⁻¹ * (Polynomial.X + Polynomial.C v) = Polynomial.C ((u - v)⁻¹ * (u - v)) := by simp [map_mul, map_sub]; ring
        rw [this, inv_mul_cancel₀ (sub_ne_zero.mpr huv), map_one]⟩
    have hsf_lin : ∀ u : K, Squarefree (Polynomial.X + Polynomial.C u) := fun u p ⟨q, hq⟩ => by
      have hp0 : p ≠ 0 := fun h0 => X_add_C_ne_zero u (by rw [hq, h0]; simp); have hq0 : q ≠ 0 := fun h0 => X_add_C_ne_zero u (by rw [hq, h0]; simp); have hd1 := congrArg Polynomial.natDegree hq
      rw [natDegree_X_add_C, natDegree_mul (mul_ne_zero hp0 hp0) hq0, natDegree_mul hp0 hp0] at hd1; have hp_deg0 : p.natDegree = 0 := by omega
      rw [eq_C_of_natDegree_eq_zero hp_deg0]; exact isUnit_C.mpr (Ne.isUnit fun hc => hp0 (by rw [eq_C_of_natDegree_eq_zero hp_deg0, hc, map_zero]))
    have hroot_inj : Function.Injective (fun i : Fin (2 * g + 1) => Dprod * (d i)⁻¹) := fun i j heq => by
      have hinv := mul_left_cancel₀ hD_ne heq; have hdeq : d i = d j := inv_injective hinv; exact Fin.castSucc_injective _ (hb (by dsimp only [d] at hdeq; linear_combination hdeq))
    have hprod_sf : ∀ s : Finset (Fin (2 * g + 1)), Squarefree (∏ i ∈ s, (Polynomial.X + Polynomial.C (Dprod * (d i)⁻¹))) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        refine squarefree_mul_iff.mpr ⟨(IsCoprime.prod_right fun j hj => hcop_lin (fun heq => ha (by rw [hroot_inj heq]; exact hj))).isRelPrime, hsf_lin _, ih⟩
    exact hprod_sf Finset.univ
  let h0 : K[X] := ∏ i : Fin (2 * g + 1), (1 + Polynomial.C (d i) * Polynomial.X)
  have hSh_h0 : S_P h = S_P h0 := by
    unfold S_P
    refine Finset.sum_bij (fun x _ => Dprod⁻¹ * x) (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ heq => mul_left_cancel₀ (inv_ne_zero hD_ne) heq) (fun t _ => ⟨Dprod * t, Finset.mem_univ _, by rw [← mul_assoc, inv_mul_cancel₀ hD_ne, one_mul]⟩)
      (fun x _ => ?_)
    have hev : h.eval x = (Dprod ^ g) ^ 2 * h0.eval (Dprod⁻¹ * x) := by
      simp only [h, h0, eval_prod, eval_add, eval_mul, eval_X, eval_C, eval_one]
      have hfac : ∀ i : Fin (2 * g + 1), x + Dprod * (d i)⁻¹ = (Dprod * (d i)⁻¹) * (1 + d i * (Dprod⁻¹ * x)) := fun i => by
        have h1 : d i * (d i)⁻¹ = 1 := mul_inv_cancel₀ (hd_ne i); have h2' : Dprod * Dprod⁻¹ = 1 := mul_inv_cancel₀ hD_ne
        calc x + Dprod * (d i)⁻¹ = Dprod * (d i)⁻¹ + (Dprod * Dprod⁻¹) * ((d i)⁻¹ * d i) * x := by
              rw [h2', mul_comm (d i)⁻¹, h1]; ring
          _ = (Dprod * (d i)⁻¹) * (1 + d i * (Dprod⁻¹ * x)) := by ring
      have hprod_eq : (∏ i : Fin (2 * g + 1), (x + Dprod * (d i)⁻¹)) = (∏ i : Fin (2 * g + 1), (Dprod * (d i)⁻¹)) * (∏ i : Fin (2 * g + 1), (1 + d i * (Dprod⁻¹ * x))) := by
        rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => hfac i
      rw [hprod_eq]; congr 1; rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_inv_distrib]; change Dprod ^ (2 * g + 1) * Dprod⁻¹ = (Dprod ^ g) ^ 2
      rw [pow_succ, mul_assoc, mul_inv_cancel₀ hD_ne, mul_one, ← pow_mul, mul_comm]
    rw [hev, quadChar_sq_mul h2 (pow_ne_zero g hD_ne)]
  have hmob : S_P f + 1 = S_P h := by
    rw [hSh_h0]; unfold S_P; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (-bLast)), ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
    have hf0 : quadChar (f.eval (-bLast)) = 0 := by
      have : f.eval (-bLast) = 0 := by dsimp only [f]; rw [eval_prod, Fin.prod_univ_castSucc]; simp [bLast]
      simp [this, quadChar]
    have hh0 : quadChar (h0.eval 0) = 1 := by simp [h0, eval_prod, quadChar]
    rw [hf0, zero_add, hh0, add_comm]; congr 1
    refine Finset.sum_bij (fun x _ => (x + bLast)⁻¹) ?_ ?_ ?_ ?_
    · intro x hx; rw [Finset.mem_erase] at hx ⊢; exact ⟨inv_ne_zero (fun h0' => hx.1 (eq_neg_of_add_eq_zero_left h0')), Finset.mem_univ _⟩
    · intro _ _ _ _ heq; linear_combination inv_injective heq
    · intro t ht; have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1; exact ⟨-bLast + t⁻¹, Finset.mem_erase.mpr ⟨fun heq => inv_ne_zero ht0 (by linear_combination heq), Finset.mem_univ _⟩, by simp⟩
    · intro x hx; have hx0 : x + bLast ≠ 0 := fun h0' => (Finset.mem_erase.mp hx).1 (eq_neg_of_add_eq_zero_left h0')
      have hev : f.eval x = ((x + bLast) ^ (g + 1)) ^ 2 * h0.eval (x + bLast)⁻¹ := by
        dsimp only [f, h0]; rw [eval_prod, eval_prod, Fin.prod_univ_castSucc]; simp only [eval_add, eval_mul, eval_X, eval_C, eval_one]
        have hfac : ∀ i : Fin (2 * g + 1), x + b (Fin.castSucc i) = (x + bLast) * (1 + d i * (x + bLast)⁻¹) := fun i => by
          have hinv : (x + bLast) * (x + bLast)⁻¹ = 1 := mul_inv_cancel₀ hx0; dsimp only [d]; linear_combination -(b (Fin.castSucc i) - bLast) * hinv
        have hprod_eq : (∏ i : Fin (2 * g + 1), (x + b (Fin.castSucc i))) = (x + bLast) ^ (2 * g + 1) * (∏ i : Fin (2 * g + 1), (1 + d i * (x + bLast)⁻¹)) := by
          trans ∏ i : Fin (2 * g + 1), ((x + bLast) * (1 + d i * (x + bLast)⁻¹))
          · exact Finset.prod_congr rfl fun i _ => hfac i
          · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hprod_eq]; change _ * (x + bLast) = _; ring
      rw [hev, quadChar_sq_mul h2 (pow_ne_zero (g + 1) hx0)]
  obtain ⟨_, hall, hasym, hsq_bnd⟩ := universal_hyperelliptic_weil_bound h2 hg hm hdeg hsf
  have hSf_le : |S_P f| ≤ (Nat.sqrt (4 * g ^ 2 * Fintype.card K) + 2 * g + 1 : ℕ) := by
    have h1 : |S_P f + 1| ≤ (Nat.sqrt (4 * g ^ 2 * Fintype.card K) + 2 * g : ℕ) := by rw [hmob]; exact hall
    have htri : |S_P f| ≤ |S_P f + 1| + 1 := by simpa using abs_sub (S_P f + 1) 1
    push_cast at h1 ⊢; linarith
  exact ⟨hm, hdeg, hsf, hmob, by rw [hmob]; exact hall, hSf_le, fun hq => by rw [hmob]; exact hasym hq, fun s hs hsge => by rw [hmob]; exact hsq_bnd s hs hsge⟩
end NormDivisibilityAndWeil
end
end Char3Chowla.UniversalWeil
