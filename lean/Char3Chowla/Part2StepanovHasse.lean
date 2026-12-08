import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-!
# Repo D Sprint 2: Zero-Geometry Formal-Group Stepanov Proof of Hasse's Bound over `F_{3^d}`
Standalone Lean 4.36 formalization of the elementary Stepanov proof of Hasse's bound in
characteristic 3 with zero algebraic geometry, zero schemes, zero divisors, zero cohomology,
and zero division by 2 or 3:
(1) `CubicRing K g` and conjugate norm degree identity `natDegree_normPoly_eq_wdeg`;
(2) Denominator-free char-3 formal-group translation operators `Delta k` & Frobenius annihilation;
(3) Triangular counting identity (`unk = eqs + 1`) and auxiliary polynomial existence;
(4) Norm divisibility, cubic Hasse bound via quadratic twist, and quartic Mobius bridge.
-/
open scoped BigOperators Polynomial Classical
open Polynomial
namespace Char3Chowla.StepanovHasse
noncomputable section

/-! ## Section 1: `CubicRing K g` & Conjugate Norm Degree Identity -/
/-- The quadratic extension ring `K[X, Y] / (Y^2 - g(X))` as explicit pairs `(A, B)`. -/
@[ext]
structure CubicRing (K : Type*) [CommRing K] (g : K[X]) where
  A : K[X]
  B : K[X]
section CubicRingAlgebra
variable {K : Type*} [CommRing K] {g : K[X]}
scoped instance cubicRingZero : Zero (CubicRing K g) := ⟨⟨0, 0⟩⟩
scoped instance cubicRingOne : One (CubicRing K g) := ⟨⟨1, 0⟩⟩
scoped instance cubicRingAdd : Add (CubicRing K g) := ⟨fun u v => ⟨u.A + v.A, u.B + v.B⟩⟩
scoped instance cubicRingNeg : Neg (CubicRing K g) := ⟨fun u => ⟨-u.A, -u.B⟩⟩
scoped instance cubicRingSub : Sub (CubicRing K g) := ⟨fun u v => ⟨u.A - v.A, u.B - v.B⟩⟩
scoped instance cubicRingMul : Mul (CubicRing K g) :=
  ⟨fun u v => ⟨u.A * v.A + u.B * v.B * g, u.A * v.B + u.B * v.A⟩⟩
scoped instance cubicRingNSMul : SMul ℕ (CubicRing K g) := ⟨fun n u => ⟨n • u.A, n • u.B⟩⟩
scoped instance cubicRingZSMul : SMul ℤ (CubicRing K g) := ⟨fun n u => ⟨n • u.A, n • u.B⟩⟩
@[simp] lemma zero_A : (0 : CubicRing K g).A = 0 := rfl
@[simp] lemma zero_B : (0 : CubicRing K g).B = 0 := rfl
@[simp] lemma one_A : (1 : CubicRing K g).A = 1 := rfl
@[simp] lemma one_B : (1 : CubicRing K g).B = 0 := rfl
@[simp] lemma add_A (u v : CubicRing K g) : (u + v).A = u.A + v.A := rfl
@[simp] lemma add_B (u v : CubicRing K g) : (u + v).B = u.B + v.B := rfl
@[simp] lemma neg_A (u : CubicRing K g) : (-u).A = -u.A := rfl
@[simp] lemma neg_B (u : CubicRing K g) : (-u).B = -u.B := rfl
@[simp] lemma sub_A (u v : CubicRing K g) : (u - v).A = u.A - v.A := rfl
@[simp] lemma sub_B (u v : CubicRing K g) : (u - v).B = u.B - v.B := rfl
@[simp] lemma mul_A (u v : CubicRing K g) : (u * v).A = u.A * v.A + u.B * v.B * g := rfl
@[simp] lemma mul_B (u v : CubicRing K g) : (u * v).B = u.A * v.B + u.B * v.A := rfl
@[simp] lemma nsmul_A (n : ℕ) (u : CubicRing K g) : (n • u).A = n • u.A := rfl
@[simp] lemma nsmul_B (n : ℕ) (u : CubicRing K g) : (n • u).B = n • u.B := rfl
@[simp] lemma zsmul_A (n : ℤ) (u : CubicRing K g) : (n • u).A = n • u.A := rfl
@[simp] lemma zsmul_B (n : ℤ) (u : CubicRing K g) : (n • u).B = n • u.B := rfl
scoped instance cubicRingCommRing : CommRing (CubicRing K g) where
  add_assoc a b c := by apply CubicRing.ext <;> simp [add_assoc]
  zero_add a := by apply CubicRing.ext <;> simp
  add_zero a := by apply CubicRing.ext <;> simp
  nsmul := (· • ·)
  nsmul_zero a := by apply CubicRing.ext <;> simp
  nsmul_succ n a := by apply CubicRing.ext <;> simp <;> ring
  zsmul := (· • ·)
  zsmul_zero' a := by apply CubicRing.ext <;> simp
  zsmul_succ' n a := by apply CubicRing.ext <;> simp [Nat.succ_eq_add_one, add_smul]
  zsmul_neg' n a := by apply CubicRing.ext <;> simp [Nat.succ_eq_add_one] <;> ring
  add_comm a b := by apply CubicRing.ext <;> simp [add_comm]
  neg_add_cancel a := by apply CubicRing.ext <;> simp
  sub_eq_add_neg a b := by apply CubicRing.ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by apply CubicRing.ext <;> simp <;> ring
  one_mul a := by apply CubicRing.ext <;> simp
  mul_one a := by apply CubicRing.ext <;> simp
  left_distrib a b c := by apply CubicRing.ext <;> simp <;> ring
  right_distrib a b c := by apply CubicRing.ext <;> simp <;> ring
  zero_mul a := by apply CubicRing.ext <;> simp
  mul_zero a := by apply CubicRing.ext <;> simp
  mul_comm a b := by apply CubicRing.ext <;> simp <;> ring
def ofPoly (p : K[X]) : CubicRing K g := ⟨p, 0⟩
def ofPolyHom : K[X] →+* CubicRing K g where
  toFun := ofPoly; map_one' := rfl; map_zero' := rfl
  map_mul' p q := by apply CubicRing.ext <;> simp [ofPoly]
  map_add' p q := by apply CubicRing.ext <;> simp [ofPoly]
@[simp] lemma ofPoly_A (p : K[X]) : (ofPoly (g := g) p).A = p := rfl
@[simp] lemma ofPoly_B (p : K[X]) : (ofPoly (g := g) p).B = 0 := rfl
@[simp] lemma ofPolyHom_apply (p : K[X]) : ofPolyHom (g := g) p = ofPoly p := rfl
scoped instance cubicRingSMul : SMul K (CubicRing K g) :=
  ⟨fun c u => ⟨Polynomial.C c * u.A, Polynomial.C c * u.B⟩⟩
@[simp] lemma smul_A (c : K) (u : CubicRing K g) : (c • u).A = Polynomial.C c * u.A := rfl
@[simp] lemma smul_B (c : K) (u : CubicRing K g) : (c • u).B = Polynomial.C c * u.B := rfl
scoped instance cubicRingAlgebra : Algebra K (CubicRing K g) where
  algebraMap := ofPolyHom.comp Polynomial.C
  smul := (· • ·)
  commutes' c u := by apply CubicRing.ext <;> simp <;> ring
  smul_def' c u := by apply CubicRing.ext <;> simp
@[simp] lemma algebraMap_A (c : K) : (algebraMap K (CubicRing K g) c).A = Polynomial.C c := rfl
@[simp] lemma algebraMap_B (c : K) : (algebraMap K (CubicRing K g) c).B = 0 := rfl
lemma algebraMap_injective : Function.Injective (algebraMap K (CubicRing K g)) := fun _ _ h =>
  C_injective (congrArg CubicRing.A h)
scoped instance cubicRingCharP {p : ℕ} [CharP K p] : CharP (CubicRing K g) p :=
  charP_of_injective_algebraMap algebraMap_injective p
def varX : CubicRing K g := ⟨Polynomial.X, 0⟩
def varY : CubicRing K g := ⟨0, 1⟩
@[simp] lemma varX_A : (varX (K := K) (g := g)).A = Polynomial.X := rfl
@[simp] lemma varX_B : (varX (K := K) (g := g)).B = 0 := rfl
@[simp] lemma varY_A : (varY (K := K) (g := g)).A = 0 := rfl
@[simp] lemma varY_B : (varY (K := K) (g := g)).B = 1 := rfl
lemma varX_pow (n : ℕ) : (varX (K := K) (g := g)) ^ n = ofPoly (Polynomial.X ^ n) := by rw [show varX = ofPolyHom Polynomial.X from rfl, ← map_pow, ofPolyHom_apply]
lemma varY_sq : (varY (K := K) (g := g)) ^ 2 = ofPoly g := by apply CubicRing.ext <;> simp [pow_two, ofPoly]
lemma ofPoly_eq_aeval_varX (p : K[X]) : ofPoly (g := g) p = Polynomial.aeval varX p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, ← hp, ← hq]; apply CubicRing.ext <;> simp [ofPoly]
  | monomial n a =>
    rw [aeval_monomial, varX_pow]; apply CubicRing.ext <;> simp [ofPoly, C_mul_X_pow_eq_monomial]
lemma eq_aeval_add_mul_varY (u : CubicRing K g) : u = Polynomial.aeval varX u.A + Polynomial.aeval varX u.B * varY := by
  rw [← ofPoly_eq_aeval_varX, ← ofPoly_eq_aeval_varX]; apply CubicRing.ext <;> simp [ofPoly]
/-- Involutive conjugation `A + B * Y ↦ A - B * Y`. -/
def conj (u : CubicRing K g) : CubicRing K g := ⟨u.A, -u.B⟩
def conjHom : CubicRing K g →+* CubicRing K g where
  toFun := conj
  map_one' := by apply CubicRing.ext <;> simp [conj]
  map_mul' u v := by apply CubicRing.ext <;> simp [conj, add_comm]
  map_zero' := by apply CubicRing.ext <;> simp [conj]
  map_add' u v := by apply CubicRing.ext <;> simp [conj, add_comm]
@[simp] lemma conjHom_apply (u : CubicRing K g) : conjHom u = conj u := rfl
@[simp] lemma conj_varX : conj (varX (K := K) (g := g)) = varX := by apply CubicRing.ext <;> simp [conj]
@[simp] lemma conj_varY : conj (varY (K := K) (g := g)) = -varY := by apply CubicRing.ext <;> simp [conj]
/-- Point evaluation homomorphism `CubicRing K g →+* K` at `(x0, y0)` with `y0^2 = g(x0)`. -/
def evalRingHom (x0 y0 : K) (hy : y0 ^ 2 = g.eval x0) : CubicRing K g →+* K where
  toFun u := u.A.eval x0 + u.B.eval x0 * y0
  map_one' := by simp
  map_mul' u v := by simp only [mul_A, mul_B, eval_add, eval_mul, ← hy]; ring
  map_zero' := by simp
  map_add' u v := by simp; ring
@[simp] lemma evalRingHom_apply (x0 y0 : K) (hy : y0 ^ 2 = g.eval x0) (u : CubicRing K g) : evalRingHom x0 y0 hy u = u.A.eval x0 + u.B.eval x0 * y0 := rfl
lemma evalRingHom_neg_eq_comp_conj (x0 y0 : K) (hy : y0 ^ 2 = g.eval x0) (hy' : (-y0) ^ 2 = g.eval x0) (u : CubicRing K g) :
    evalRingHom x0 (-y0) hy' u = evalRingHom x0 y0 hy (conj u) := by simp [conj]
/-- Weighted degree `w(A + B Y) = max(2 deg A, 2 deg B + 3)` (with `w(0) = 0`). -/
def wdeg (u : CubicRing K g) : ℕ := max (if u.A = 0 then 0 else 2 * u.A.natDegree) (if u.B = 0 then 0 else 2 * u.B.natDegree + 3)
/-- Conjugate norm polynomial `N(A + B Y) = A^2 - B^2 g ∈ K[X]`. -/
def normPoly (u : CubicRing K g) : K[X] := u.A ^ 2 - u.B ^ 2 * g
@[simp] lemma wdeg_zero : wdeg (0 : CubicRing K g) = 0 := by simp [wdeg]
@[simp] lemma wdeg_one : wdeg (1 : CubicRing K g) = 0 := by simp [wdeg]
@[simp] lemma wdeg_neg (u : CubicRing K g) : wdeg (-u) = wdeg u := by simp [wdeg]
lemma wdeg_algebraMap (c : K) : wdeg (algebraMap K (CubicRing K g) c) = 0 := by
  by_cases hc : c = 0 <;> simp [hc, wdeg]
lemma wdeg_varX [Nontrivial K] : wdeg (varX (K := K) (g := g)) = 2 := by simp [wdeg, X_ne_zero]
lemma wdeg_varY [Nontrivial K] : wdeg (varY (K := K) (g := g)) = 3 := by simp [wdeg]
lemma normPoly_mul (u v : CubicRing K g) : normPoly (u * v) = normPoly u * normPoly v := by simp only [normPoly, mul_A, mul_B]; ring
lemma wdeg_add_le (u v : CubicRing K g) : wdeg (u + v) ≤ max (wdeg u) (wdeg v) := by
  unfold wdeg
  have hA : (if u.A + v.A = 0 then 0 else 2 * (u.A + v.A).natDegree) ≤ max (if u.A = 0 then 0 else 2 * u.A.natDegree) (if v.A = 0 then 0 else 2 * v.A.natDegree) := by
    by_cases h1 : u.A + v.A = 0; · simp [h1]
    by_cases h2 : u.A = 0; · simp [h2, show v.A ≠ 0 by intro hv; exact h1 (by simp [h2, hv])]
    by_cases h3 : v.A = 0; · simp [h2, h3]
    simp only [h1, h2, h3, ↓reduceIte]; have := natDegree_add_le u.A v.A; omega
  have hB : (if u.B + v.B = 0 then 0 else 2 * (u.B + v.B).natDegree + 3) ≤ max (if u.B = 0 then 0 else 2 * u.B.natDegree + 3) (if v.B = 0 then 0 else 2 * v.B.natDegree + 3) := by
    by_cases h1 : u.B + v.B = 0; · simp [h1]
    by_cases h2 : u.B = 0; · simp [h2, show v.B ≠ 0 by intro hv; exact h1 (by simp [h2, hv])]
    by_cases h3 : v.B = 0; · simp [h2, h3]
    simp only [h1, h2, h3, ↓reduceIte]; have := natDegree_add_le u.B v.B; omega
  exact max_le (le_trans hA (max_le_max (le_max_left _ _) (le_max_left _ _))) (le_trans hB (max_le_max (le_max_right _ _) (le_max_right _ _)))
lemma wdeg_sum_le {ι : Type*} (s : Finset ι) (f : ι → CubicRing K g) (D : ℕ) (hf : ∀ i ∈ s, wdeg (f i) ≤ D) : wdeg (∑ i ∈ s, f i) ≤ D := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]; exact le_trans (wdeg_add_le _ _) (max_le (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))
lemma wdeg_smul_le (c : K) (u : CubicRing K g) : wdeg (c • u) ≤ wdeg u := by
  unfold wdeg; apply max_le_max
  · by_cases h2 : u.A = 0; · simp [smul_A, h2]
    by_cases h1 : Polynomial.C c * u.A = 0; · simp [smul_A, h1]
    simp only [smul_A, h1, h2, ↓reduceIte]; have := natDegree_C_mul_le c u.A; omega
  · by_cases h2 : u.B = 0; · simp [smul_B, h2]
    by_cases h1 : Polynomial.C c * u.B = 0; · simp [smul_B, h1]
    simp only [smul_B, h1, h2, ↓reduceIte]; have := natDegree_C_mul_le c u.B; omega
end CubicRingAlgebra
section CubicRingDomain
variable {K : Type*} [Field K] {g : K[X]}
/-- **Headline Theorem (Section 1)**: For nonzero `u ∈ CubicRing K g` with `g` monic of degree 3,
`normPoly u ≠ 0` and `(normPoly u).natDegree = wdeg u` by even vs odd degree parity. -/
theorem natDegree_normPoly_eq_wdeg (hg_monic : g.Monic) (hg_deg : g.natDegree = 3) {u : CubicRing K g} (hu : u ≠ 0) : normPoly u ≠ 0 ∧ (normPoly u).natDegree = wdeg u := by
  have hg_ne : g ≠ 0 := hg_monic.ne_zero
  by_cases hB : u.B = 0
  · have hA : u.A ≠ 0 := fun h => hu (by apply CubicRing.ext <;> simp [h, hB])
    rw [show normPoly u = u.A ^ 2 by simp [normPoly, hB]]
    exact ⟨pow_ne_zero 2 hA, by rw [natDegree_pow, wdeg]; simp [hA, hB]⟩
  · by_cases hA : u.A = 0
    · rw [show normPoly u = -(u.B ^ 2 * g) by simp [normPoly, hA]]
      have hne : u.B ^ 2 * g ≠ 0 := mul_ne_zero (pow_ne_zero 2 hB) hg_ne
      refine ⟨neg_ne_zero.mpr hne, ?_⟩
      rw [natDegree_neg, natDegree_mul (pow_ne_zero 2 hB) hg_ne, natDegree_pow, hg_deg, wdeg]; simp [hA, hB]
    · have hdA : (u.A ^ 2).natDegree = 2 * u.A.natDegree := natDegree_pow u.A 2
      have hdB : (u.B ^ 2 * g).natDegree = 2 * u.B.natDegree + 3 := by rw [natDegree_mul (pow_ne_zero 2 hB) hg_ne, natDegree_pow, hg_deg]
      have hne_deg : (u.A ^ 2).natDegree ≠ (u.B ^ 2 * g).natDegree := by omega
      refine ⟨fun h0 => hne_deg (congrArg Polynomial.natDegree (sub_eq_zero.mp h0)), ?_⟩
      unfold normPoly wdeg; simp only [hA, hB, ↓reduceIte]; rcases lt_or_gt_of_ne hne_deg with hlt | hgt
      · rw [natDegree_sub_eq_right_of_natDegree_lt hlt, hdB]; omega
      · rw [natDegree_sub_eq_left_of_natDegree_lt hgt, hdA]; omega
lemma mul_ne_zero_of_monic_deg3 (hg_monic : g.Monic) (hg_deg : g.natDegree = 3) {u v : CubicRing K g} (hu : u ≠ 0) (hv : v ≠ 0) : u * v ≠ 0 := fun h0 => by
  have h1 := (natDegree_normPoly_eq_wdeg hg_monic hg_deg hu).1; have h2 := (natDegree_normPoly_eq_wdeg hg_monic hg_deg hv).1
  exact mul_ne_zero h1 h2 (by rw [← normPoly_mul, h0]; simp [normPoly])
lemma wdeg_mul_eq (hg_monic : g.Monic) (hg_deg : g.natDegree = 3) {u v : CubicRing K g} (hu : u ≠ 0) (hv : v ≠ 0) : wdeg (u * v) = wdeg u + wdeg v := by
  have h1 := natDegree_normPoly_eq_wdeg hg_monic hg_deg hu; have h2 := natDegree_normPoly_eq_wdeg hg_monic hg_deg hv
  have h3 := natDegree_normPoly_eq_wdeg hg_monic hg_deg (mul_ne_zero_of_monic_deg3 hg_monic hg_deg hu hv); rw [← h3.2, ← h1.2, ← h2.2, normPoly_mul, natDegree_mul h1.1 h2.1]
lemma wdeg_mul_le (hg_monic : g.Monic) (hg_deg : g.natDegree = 3) (u v : CubicRing K g) : wdeg (u * v) ≤ wdeg u + wdeg v := by
  by_cases hu : u = 0; · simp [hu]
  by_cases hv : v = 0; · simp [hv]
  rw [wdeg_mul_eq hg_monic hg_deg hu hv]
lemma wdeg_pow_eq (hg_monic : g.Monic) (hg_deg : g.natDegree = 3) {u : CubicRing K g} (hu : u ≠ 0) (n : ℕ) : u ^ n ≠ 0 ∧ wdeg (u ^ n) = n * wdeg u := by
  induction n with
  | zero => simp [show (1 : CubicRing K g) ≠ 0 from fun h => one_ne_zero (congrArg CubicRing.A h)]
  | succ n ih =>
    rw [pow_succ]; refine ⟨mul_ne_zero_of_monic_deg3 hg_monic hg_deg ih.1 hu, ?_⟩; rw [wdeg_mul_eq hg_monic hg_deg ih.1 hu, ih.2]; ring
lemma wdeg_smul_eq {c : K} (hc : c ≠ 0) (u : CubicRing K g) : wdeg (c • u) = wdeg u := by
  unfold wdeg; have hC : Polynomial.C c ≠ 0 := C_ne_zero.mpr hc; simp only [smul_A, smul_B, mul_eq_zero, hC, false_or, natDegree_C_mul hc]
lemma wdeg_add_eq_left_of_lt {u v : CubicRing K g} (hu : u ≠ 0) (hlt : v = 0 ∨ wdeg v < wdeg u) : u + v ≠ 0 ∧ wdeg (u + v) = wdeg u := by
  rcases hlt with rfl | hlt; · simp [hu]
  have hne : u + v ≠ 0 := fun h0 => by
    have : u = -v := eq_neg_of_add_eq_zero_left h0; rw [this, wdeg_neg] at hlt; exact lt_irrefl _ hlt
  refine ⟨hne, le_antisymm (le_trans (wdeg_add_le u v) (max_le le_rfl (le_of_lt hlt))) ?_⟩
  have hle : wdeg u ≤ max (wdeg (u + v)) (wdeg v) := by
    conv_lhs => rw [show u = (u + v) + (-v) by ring]
    simpa [wdeg_neg] using wdeg_add_le (u + v) (-v)
  omega
end CubicRingDomain

/-! ## Section 2: Denominator-Free Char-3 Formal-Group Translation Operators `Δ^(k)` -/
section PowerSeriesHelpers
def divX {R : Type*} [CommRing R] (s : PowerSeries R) : PowerSeries R := PowerSeries.mk fun n => PowerSeries.coeff (n + 1) s
@[simp] lemma coeff_divX {R : Type*} [CommRing R] (s : PowerSeries R) (n : ℕ) : PowerSeries.coeff n (divX s) = PowerSeries.coeff (n + 1) s := PowerSeries.coeff_mk n _
lemma coeff_X_mul_eq {R : Type*} [CommRing R] (s : PowerSeries R) (n : ℕ) : PowerSeries.coeff (n + 1) (PowerSeries.X * s) = PowerSeries.coeff n s := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single 1]
  · simp [PowerSeries.coeff_X]
  · intro b _ hb; simp [PowerSeries.coeff_X, hb]
  · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))
lemma X_mul_divX_add {R : Type*} [CommRing R] (s : PowerSeries R) : PowerSeries.C (PowerSeries.constantCoeff s) + PowerSeries.X * divX s = s := by
  apply PowerSeries.ext; intro n; cases n <;> simp
lemma X_mul_divX_of_coeff_zero {R : Type*} [CommRing R] {s : PowerSeries R} (h0 : PowerSeries.coeff 0 s = 0) : PowerSeries.X * divX s = s := by
  have h := X_mul_divX_add s; rw [← PowerSeries.coeff_zero_eq_constantCoeff, h0, map_zero, zero_add] at h; exact h
lemma X_mul_cancel {R : Type*} [CommRing R] {s t : PowerSeries R} (h : PowerSeries.X * s = PowerSeries.X * t) : s = t := by
  apply PowerSeries.ext; intro n; simpa [coeff_X_mul_eq] using congrArg (PowerSeries.coeff (n + 1)) h
lemma X_pow_mul_cancel {R : Type*} [CommRing R] (k : ℕ) {s t : PowerSeries R} (h : PowerSeries.X ^ k * s = PowerSeries.X ^ k * t) : s = t := by
  induction k with
  | zero => simpa using h
  | succ k ih => exact ih (X_mul_cancel (by simpa [pow_succ, mul_assoc, mul_left_comm] using h))
lemma coeff_X_pow_mul_eq_zero {R : Type*} [CommRing R] {m k : ℕ} (h : k < m) (s : PowerSeries R) : PowerSeries.coeff k (PowerSeries.X ^ m * s) = 0 := by
  rw [PowerSeries.coeff_mul]; apply Finset.sum_eq_zero; intro p hp
  have : p.1 ≠ m := by have := Finset.mem_antidiagonal.mp hp; omega
  simp [PowerSeries.coeff_X_pow, this]
lemma coeff_X_pow_mul_add {R : Type*} [CommRing R] (m n : ℕ) (s : PowerSeries R) : PowerSeries.coeff (m + n) (PowerSeries.X ^ m * s) = PowerSeries.coeff n s := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single m]
  · simp [PowerSeries.coeff_X_pow]
  · intro b _ hb; simp [PowerSeries.coeff_X_pow, hb]
  · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))
lemma coeff_mul_0 {R : Type*} [CommRing R] (s t : PowerSeries R) : PowerSeries.coeff 0 (s * t) = PowerSeries.coeff 0 s * PowerSeries.coeff 0 t := by
  simp [PowerSeries.coeff_zero_eq_constantCoeff]
lemma coeff_mul_1 {R : Type*} [CommRing R] (s t : PowerSeries R) : PowerSeries.coeff 1 (s * t) = PowerSeries.coeff 0 s * PowerSeries.coeff 1 t + PowerSeries.coeff 1 s * PowerSeries.coeff 0 t := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; simp [Finset.sum_range_succ]
lemma coeff_mul_2 {R : Type*} [CommRing R] (s t : PowerSeries R) : PowerSeries.coeff 2 (s * t) = PowerSeries.coeff 0 s * PowerSeries.coeff 2 t + PowerSeries.coeff 1 s * PowerSeries.coeff 1 t + PowerSeries.coeff 2 s * PowerSeries.coeff 0 t := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; simp [Finset.sum_range_succ]
lemma coeff_mul_3 {R : Type*} [CommRing R] (s t : PowerSeries R) : PowerSeries.coeff 3 (s * t) = PowerSeries.coeff 0 s * PowerSeries.coeff 3 t + PowerSeries.coeff 1 s * PowerSeries.coeff 2 t + PowerSeries.coeff 2 s * PowerSeries.coeff 1 t + PowerSeries.coeff 3 s * PowerSeries.coeff 0 t := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; simp [Finset.sum_range_succ]
lemma coeff_mul_4 {R : Type*} [CommRing R] (s t : PowerSeries R) : PowerSeries.coeff 4 (s * t) = PowerSeries.coeff 0 s * PowerSeries.coeff 4 t + PowerSeries.coeff 1 s * PowerSeries.coeff 3 t + PowerSeries.coeff 2 s * PowerSeries.coeff 2 t + PowerSeries.coeff 3 s * PowerSeries.coeff 1 t + PowerSeries.coeff 4 s * PowerSeries.coeff 0 t := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; simp [Finset.sum_range_succ]
lemma pow_three_pow_eq_C_add_X_pow {R : Type*} [CommRing R] [CharP R 3] (d : ℕ) (s : PowerSeries R) : s ^ (3 ^ d) = PowerSeries.C ((PowerSeries.constantCoeff s) ^ (3 ^ d)) +
      PowerSeries.X ^ (3 ^ d) * (divX s) ^ (3 ^ d) := by
  have : CharP (PowerSeries R) 3 := charP_of_injective_ringHom PowerSeries.C_injective 3; have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  conv_lhs => rw [← X_mul_divX_add s]
  rw [add_pow_char_pow, ← map_pow, mul_pow]
/-- Negating the formal indeterminate `z ↦ -z` on `PowerSeries R`. -/
def negZ {R : Type*} [CommRing R] : PowerSeries R →+* PowerSeries R where
  toFun s := PowerSeries.mk fun n => (-1 : R) ^ n * PowerSeries.coeff n s
  map_one' := by apply PowerSeries.ext; intro n; cases n <;> simp
  map_mul' s t := by
    apply PowerSeries.ext; intro n; simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_; rw [← Finset.mem_antidiagonal.mp hp, pow_add]; ring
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
/-- Pure ring-theoretic cleared-denominator chord-and-tangent identity (zero division by 2 or 3). -/
lemma chord_tangent_cleared_identity {S : Type*} [CommRing S] (X0 Y0 a2 a4 a6 z u L Xz Yz : S) (h1 : Y0 ^ 2 = X0 ^ 3 + a2 * X0 ^ 2 + a4 * X0 + a6)
    (h2 : u = 1 + a2 * (z ^ 2 * u) + a4 * (z ^ 2 * u) ^ 2 + a6 * (z ^ 2 * u) ^ 3)
    (h3 : L * (1 - X0 * (z ^ 2 * u)) = -(1 + Y0 * z * (z ^ 2 * u)))
    (h4 : (z ^ 2 * u) * Xz = L ^ 2 * u - 1 - (X0 + a2) * (z ^ 2 * u))
    (h5 : z * Yz = -L * (Xz - X0) - z * Y0) :
    (1 - X0 * (z ^ 2 * u)) * (z ^ 8 * (u ^ 3 * (Xz ^ 3 + a2 * Xz ^ 2 + a4 * Xz + a6 - Yz ^ 2))) = 0 := by
  set T : S := z ^ 2 * u
  let Q : S → S := fun t =>
    z ^ 2 * (t ^ 3 + a2 * T * t ^ 2 + a4 * T ^ 2 * t + a6 * T ^ 3) - T * (L * (t - X0 * T) + z * T * Y0) ^ 2
  have hQ_X : Q (X0 * T) = 0 := by dsimp only [Q]; linear_combination -z ^ 2 * T ^ 3 * h1
  have hQ_1 : Q 1 = 0 := by
    dsimp only [Q]; have hL1 : L * (1 - X0 * T) + z * T * Y0 = -1 := by linear_combination h3
    rw [hL1]; linear_combination -z ^ 2 * h2
  have hQ_Xz : (1 - X0 * T) * Q (T * Xz) = 0 := by
    have hlin : (1 - X0 * T) * Q (T * Xz) = (T * Xz - X0 * T) * Q 1 + (1 - T * Xz) * Q (X0 * T) := by
      dsimp only [Q]; linear_combination (1 - X0 * T) * (T * Xz - X0 * T) * (T * Xz - 1) * z ^ 2 * h4
    rw [hlin, hQ_1, hQ_X, mul_zero, mul_zero, add_zero]
  have hsq : z ^ 2 * Yz ^ 2 = (L * (Xz - X0) + z * Y0) ^ 2 := by rw [← mul_pow, h5]; ring
  have hQeq : z ^ 8 * (u ^ 3 * (Xz ^ 3 + a2 * Xz ^ 2 + a4 * Xz + a6 - Yz ^ 2)) = Q (T * Xz) := by
    dsimp only [Q]; linear_combination -T ^ 3 * hsq
  rw [hQeq]; exact hQ_Xz
end PowerSeriesHelpers
section FormalGroupSeries
variable {K : Type*} [Field K]
/-- Denominator-free formal-group coefficients `u_n ∈ K` solving
`u(z) = 1 + a2 z^2 u + a4 z^4 u^2 + a6 z^6 u^3` (zero division by 2 or 3). -/
def fgUCoeff (a2 a4 a6 : K) : ℕ → K
  | 0 => 1
  | n + 1 =>
    (if n + 1 ≥ 2 then a2 * fgUCoeff a2 a4 a6 (n - 1) else 0) +
    (if n + 1 ≥ 4 then a4 * ∑ i ∈ Finset.range (n - 2), if i < n + 1 ∧ n - 3 - i < n + 1 then fgUCoeff a2 a4 a6 i * fgUCoeff a2 a4 a6 (n - 3 - i) else 0
     else 0) +
    (if n + 1 ≥ 6 then a6 * ∑ i ∈ Finset.range (n - 4), ∑ j ∈ Finset.range (n - 4 - i), if i < n + 1 ∧ j < n + 1 ∧ n - 5 - i - j < n + 1 then
        fgUCoeff a2 a4 a6 i * fgUCoeff a2 a4 a6 j * fgUCoeff a2 a4 a6 (n - 5 - i - j) else 0
     else 0)
def fgU (a2 a4 a6 : K) : PowerSeries K := PowerSeries.mk (fgUCoeff a2 a4 a6)
@[simp] lemma coeff_fgU (a2 a4 a6 : K) (n : ℕ) : PowerSeries.coeff n (fgU a2 a4 a6) = fgUCoeff a2 a4 a6 n := PowerSeries.coeff_mk n _
lemma fgUCoeff_zero (a2 a4 a6 : K) : fgUCoeff a2 a4 a6 0 = 1 := by simp [fgUCoeff]
lemma fgUCoeff_one (a2 a4 a6 : K) : fgUCoeff a2 a4 a6 1 = 0 := by simp [fgUCoeff]
lemma fgUCoeff_two (a2 a4 a6 : K) : fgUCoeff a2 a4 a6 2 = a2 := by simp [fgUCoeff]
lemma fgUCoeff_three (a2 a4 a6 : K) : fgUCoeff a2 a4 a6 3 = 0 := by simp [fgUCoeff]
lemma fgUCoeff_four (a2 a4 a6 : K) : fgUCoeff a2 a4 a6 4 = a2 ^ 2 + a4 := by simp [fgUCoeff, pow_two]
lemma fgUCoeff_odd (a2 a4 a6 : K) : ∀ n : ℕ, Odd n → fgUCoeff a2 a4 a6 n = 0 := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hodd; cases n with
    | zero => exact absurd hodd (by decide)
    | succ n =>
      unfold fgUCoeff
      have t1 : (if n + 1 ≥ 2 then a2 * fgUCoeff a2 a4 a6 (n - 1) else 0) = 0 := by
        split_ifs with h2
        · rw [ih (n - 1) (by omega) (by rcases hodd with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩), mul_zero]
        · rfl
      have t2 : (if n + 1 ≥ 4 then a4 * ∑ i ∈ Finset.range (n - 2), if i < n + 1 ∧ n - 3 - i < n + 1 then fgUCoeff a2 a4 a6 i * fgUCoeff a2 a4 a6 (n - 3 - i) else 0 else 0) = 0 := by
        split_ifs with h4
        · rw [Finset.sum_eq_zero, mul_zero]; intro i hi; have hi' : i < n - 2 := Finset.mem_range.mp hi; split_ifs
          · rcases Nat.even_or_odd i with ⟨m, hm⟩ | ho
            · rw [ih (n - 3 - i) (by omega) (by rcases hodd with ⟨k, hk⟩; exact ⟨k - m - 2, by omega⟩), mul_zero]
            · rw [ih i (by omega) ho, zero_mul]
          · rfl
        · rfl
      have t3 : (if n + 1 ≥ 6 then a6 * ∑ i ∈ Finset.range (n - 4), ∑ j ∈ Finset.range (n - 4 - i), if i < n + 1 ∧ j < n + 1 ∧ n - 5 - i - j < n + 1 then fgUCoeff a2 a4 a6 i * fgUCoeff a2 a4 a6 j * fgUCoeff a2 a4 a6 (n - 5 - i - j) else 0 else 0) = 0 := by
        split_ifs with h6
        · rw [Finset.sum_eq_zero, mul_zero]; intro i hi; have hi' : i < n - 4 := Finset.mem_range.mp hi
          apply Finset.sum_eq_zero; intro j hj; have hj' : j < n - 4 - i := Finset.mem_range.mp hj; split_ifs
          · rcases Nat.even_or_odd i with ⟨m1, hm1⟩ | h1
            · rcases Nat.even_or_odd j with ⟨m2, hm2⟩ | h2
              · rw [ih (n - 5 - i - j) (by omega) (by rcases hodd with ⟨k, hk⟩; exact ⟨k - m1 - m2 - 3, by omega⟩), mul_zero]
              · rw [ih j (by omega) h2, mul_zero, zero_mul]
            · rw [ih i (by omega) h1, zero_mul, zero_mul]
          · rfl
        · rfl
      rw [t1, t2, t3, add_zero, add_zero]
lemma coeff_fgU_sq (a2 a4 a6 : K) (m : ℕ) : PowerSeries.coeff m ((fgU a2 a4 a6) ^ 2) = ∑ i ∈ Finset.range (m + 1), fgUCoeff a2 a4 a6 i * fgUCoeff a2 a4 a6 (m - i) := by
  rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; simp
lemma coeff_fgU_cube (a2 a4 a6 : K) (m : ℕ) : PowerSeries.coeff m ((fgU a2 a4 a6) ^ 3) = ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1 - i),
        fgUCoeff a2 a4 a6 i * fgUCoeff a2 a4 a6 j * fgUCoeff a2 a4 a6 (m - i - j) := by
  rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; simp_rw [coeff_fgU_sq, coeff_fgU, Finset.sum_mul]
  let S1 := (Finset.range (m + 1)).sigma fun k => Finset.range (k + 1); let S2 := (Finset.range (m + 1)).sigma fun i => Finset.range (m + 1 - i)
  change (∑ k ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (k + 1), fgUCoeff a2 a4 a6 i * fgUCoeff a2 a4 a6 (k - i) * fgUCoeff a2 a4 a6 (m - k)) = _
  rw [Finset.sum_sigma' (Finset.range (m + 1)) (fun k => Finset.range (k + 1)) (fun k i => fgUCoeff a2 a4 a6 i * fgUCoeff a2 a4 a6 (k - i) * fgUCoeff a2 a4 a6 (m - k)),
      Finset.sum_sigma' (Finset.range (m + 1)) (fun i => Finset.range (m + 1 - i)) (fun i j => fgUCoeff a2 a4 a6 i * fgUCoeff a2 a4 a6 j * fgUCoeff a2 a4 a6 (m - i - j))]
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
  · intro p1 hp1 p2 hp2 h
    simp only [Finset.mem_sigma, Finset.mem_range] at hp1 hp2; have hfst : p1.2 = p2.2 := congrArg Sigma.fst h
    have hsnd : p1.1 - p1.2 = p2.1 - p2.2 := by simpa [hfst] using congrArg Sigma.snd h
    exact Sigma.ext (by omega) (heq_of_eq hfst)
  · intro q hq; simp only [Finset.mem_sigma, Finset.mem_range] at hq
    exact ⟨⟨q.1 + q.2, q.1⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, by ext <;> simp⟩
  · intro p hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp
    rw [show m - p.1 = m - p.2 - (p.1 - p.2) by omega]
theorem fgU_eq (a2 a4 a6 : K) : fgU a2 a4 a6 = 1 + PowerSeries.C a2 * PowerSeries.X ^ 2 * fgU a2 a4 a6 + PowerSeries.C a4 * PowerSeries.X ^ 4 * (fgU a2 a4 a6) ^ 2 +
      PowerSeries.C a6 * PowerSeries.X ^ 6 * (fgU a2 a4 a6) ^ 3 := by
  apply PowerSeries.ext; intro n; cases n with
  | zero => simp [fgUCoeff_zero, mul_assoc]
  | succ n =>
    simp only [map_add, coeff_fgU, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte, zero_add]
    have hmulC : ∀ (c : K) (k : ℕ) (s : PowerSeries K), PowerSeries.coeff (n + 1) (PowerSeries.C c * PowerSeries.X ^ k * s) =
          if n + 1 ≥ k then c * PowerSeries.coeff (n + 1 - k) s else 0 := by
      intro c k s; rw [mul_assoc, PowerSeries.coeff_C_mul]; split_ifs with hk
      · conv_lhs => rw [show n + 1 = k + (n + 1 - k) by omega]
        rw [coeff_X_pow_mul_add]
      · rw [coeff_X_pow_mul_eq_zero (by omega), mul_zero]
    rw [hmulC a2 2, hmulC a4 4, hmulC a6 6]; unfold fgUCoeff; congr 1
    · congr 1
      · split_ifs
        · simp [show n + 1 - 2 = n - 1 by omega]
        · rfl
      · split_ifs with h4
        · rw [coeff_fgU_sq]; congr 1; rw [show n + 1 - 4 + 1 = n - 2 by omega]
          refine Finset.sum_congr rfl fun i hi => ?_
          have := Finset.mem_range.mp hi; simp [show i < n + 1 ∧ n - 3 - i < n + 1 by omega]
        · rfl
    · split_ifs with h6
      · rw [coeff_fgU_cube]; congr 1; rw [show n + 1 - 6 + 1 = n - 4 by omega]
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
        have := Finset.mem_range.mp hi; have := Finset.mem_range.mp hj
        simp [show i < n + 1 ∧ j < n + 1 ∧ n - 5 - i - j < n + 1 by omega]
      · rfl
/-- Explicit Weierstrass cubic `X^3 + a2 X^2 + a4 X + a6`. -/
def cubicPoly (a2 a4 a6 : K) : K[X] := Polynomial.X ^ 3 + (Polynomial.C a2 * Polynomial.X ^ 2 + Polynomial.C a4 * Polynomial.X + Polynomial.C a6)
lemma cubicPoly_natDegree (a2 a4 a6 : K) : (cubicPoly a2 a4 a6).natDegree = 3 := by
  unfold cubicPoly
  have hd : (Polynomial.C a2 * Polynomial.X ^ 2 + Polynomial.C a4 * Polynomial.X + Polynomial.C a6).natDegree < (Polynomial.X ^ 3 : K[X]).natDegree := by
    rw [natDegree_X_pow]; have h2 : (Polynomial.C a2 * (Polynomial.X ^ 2 : K[X])).natDegree ≤ 2 := le_trans (natDegree_C_mul_le a2 _) (by simp)
    have h1 : (Polynomial.C a4 * (Polynomial.X : K[X])).natDegree ≤ 1 := le_trans (natDegree_C_mul_le a4 _) (by simp)
    have h0 : (Polynomial.C a6).natDegree ≤ 0 := by simp
    exact lt_of_le_of_lt (natDegree_add_le _ _) (max_lt (lt_of_le_of_lt (natDegree_add_le _ _) (max_lt (by omega) (by omega))) (by omega))
  rw [natDegree_add_eq_left_of_natDegree_lt hd, natDegree_X_pow]
lemma cubicPoly_monic (a2 a4 a6 : K) : (cubicPoly a2 a4 a6).Monic := by rw [Monic, leadingCoeff, cubicPoly_natDegree]; unfold cubicPoly; simp [coeff_X_pow, coeff_C_mul]
lemma eq_cubicPoly_of_monic_deg3 {g : K[X]} (hm : g.Monic) (hd : g.natDegree = 3) : g = cubicPoly (g.coeff 2) (g.coeff 1) (g.coeff 0) := by
  ext n
  have hle : ∀ m > 3, g.coeff m = 0 := fun m hm' => coeff_eq_zero_of_natDegree_lt (by omega)
  have h3 : g.coeff 3 = 1 := by rw [← hd]; exact hm.leadingCoeff
  unfold cubicPoly; match n with
  | 0 | 1 | 2 => simp
  | 3 => simp [h3]
  | n + 4 => rw [hle (n + 4) (by omega)]; simp [coeff_X_pow]
lemma cubicPoly_derivative (a2 a4 a6 : K) : derivative (cubicPoly a2 a4 a6) = Polynomial.C (3 : K) * Polynomial.X ^ 2 + Polynomial.C (2 * a2) * Polynomial.X + Polynomial.C a4 := by
  unfold cubicPoly; simp only [map_add, derivative_X_pow, derivative_C_mul_X_pow, derivative_C_mul_X, derivative_C, add_zero, map_mul, map_ofNat, Nat.cast_ofNat]; ring
section TranslationSeries
variable (a2 a4 a6 : K)
local notation "gC" => cubicPoly a2 a4 a6
local notation "CR" => CubicRing K (cubicPoly a2 a4 a6)
lemma eq_zero_of_mul_left_inv {S : Type*} [CommRing S] {a b x : S} (hinv : a * b = 1) (hx : b * x = 0) : x = 0 := by
  rw [← one_mul x, ← hinv, mul_assoc, hx, mul_zero]
lemma algebraMap_K_ps (c : K) : algebraMap K (PowerSeries CR) c = PowerSeries.C (algebraMap K CR c) := by
  rw [IsScalarTower.algebraMap_apply K CR (PowerSeries CR), PowerSeries.algebraMap_eq]
def fgUS : PowerSeries CR := PowerSeries.map (algebraMap K CR) (fgU a2 a4 a6)
lemma coeff_fgUS (n : ℕ) : PowerSeries.coeff n (fgUS a2 a4 a6) = algebraMap K CR (fgUCoeff a2 a4 a6 n) := by simp [fgUS]
lemma fgUS_isUnit : IsUnit (fgUS a2 a4 a6) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_fgUS, fgUCoeff_zero, map_one]; exact isUnit_one
def fgUSInv : PowerSeries CR := ((fgUS_isUnit a2 a4 a6).unit⁻¹ : Units (PowerSeries CR))
lemma fgUSInv_mul : fgUSInv a2 a4 a6 * fgUS a2 a4 a6 = 1 := IsUnit.val_inv_mul (fgUS_isUnit a2 a4 a6)
lemma fgUS_mul_inv : fgUS a2 a4 a6 * fgUSInv a2 a4 a6 = 1 := IsUnit.mul_val_inv (fgUS_isUnit a2 a4 a6)
def fgD : PowerSeries CR := 1 - PowerSeries.C varX * PowerSeries.X ^ 2 * fgUS a2 a4 a6
lemma coeff_fgD_0 : PowerSeries.coeff 0 (fgD a2 a4 a6) = 1 := by simp [fgD, mul_assoc]
lemma fgD_isUnit : IsUnit (fgD a2 a4 a6) := by rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_fgD_0]; exact isUnit_one
def fgDInv : PowerSeries CR := ((fgD_isUnit a2 a4 a6).unit⁻¹ : Units (PowerSeries CR))
lemma fgDInv_mul : fgDInv a2 a4 a6 * fgD a2 a4 a6 = 1 := IsUnit.val_inv_mul (fgD_isUnit a2 a4 a6)
lemma fgD_mul_inv : fgD a2 a4 a6 * fgDInv a2 a4 a6 = 1 := IsUnit.mul_val_inv (fgD_isUnit a2 a4 a6)
def fgN : PowerSeries CR := -(1 + PowerSeries.C varY * PowerSeries.X ^ 3 * fgUS a2 a4 a6)
def fgL : PowerSeries CR := fgN a2 a4 a6 * fgDInv a2 a4 a6
lemma fgL_mul_fgD : fgL a2 a4 a6 * fgD a2 a4 a6 = fgN a2 a4 a6 := by unfold fgL; rw [mul_assoc, fgDInv_mul, mul_one]
def fgZ2X : PowerSeries CR := (fgL a2 a4 a6) ^ 2 - fgUSInv a2 a4 a6 - PowerSeries.C (varX + algebraMap K CR a2) * PowerSeries.X ^ 2
def fgX : PowerSeries CR := divX (divX (fgZ2X a2 a4 a6))
def fgZY : PowerSeries CR := -fgL a2 a4 a6 * (fgX a2 a4 a6 - PowerSeries.C varX) - PowerSeries.C varY * PowerSeries.X
def fgY : PowerSeries CR := divX (fgZY a2 a4 a6)
lemma coeff_fgL_low : PowerSeries.coeff 0 (fgL a2 a4 a6) = -1 ∧ PowerSeries.coeff 1 (fgL a2 a4 a6) = 0 ∧
    PowerSeries.coeff 2 (fgL a2 a4 a6) = -varX ∧ PowerSeries.coeff 3 (fgL a2 a4 a6) = -varY ∧
    PowerSeries.coeff 4 (fgL a2 a4 a6) = -(varX ^ 2 + varX * algebraMap K CR a2) := by
  have hcD : ∀ n, PowerSeries.coeff n (fgD a2 a4 a6) = (if n = 0 then 1 else 0) - varX * PowerSeries.coeff n (PowerSeries.X ^ 2 * fgUS a2 a4 a6) := fun n => by
    rw [fgD, map_sub, PowerSeries.coeff_one, mul_assoc, PowerSeries.coeff_C_mul]
  have hcN : ∀ n, PowerSeries.coeff n (fgN a2 a4 a6) = -((if n = 0 then 1 else 0) + varY * PowerSeries.coeff n (PowerSeries.X ^ 3 * fgUS a2 a4 a6)) := fun n => by
    rw [fgN, map_neg, map_add, PowerSeries.coeff_one, mul_assoc, PowerSeries.coeff_C_mul]
  have d0 := coeff_fgD_0 a2 a4 a6
  have d1 : PowerSeries.coeff 1 (fgD a2 a4 a6) = 0 := by rw [hcD 1, coeff_X_pow_mul_eq_zero (by omega)]; simp
  have d2 : PowerSeries.coeff 2 (fgD a2 a4 a6) = -varX := by rw [hcD 2]; change 0 - varX * PowerSeries.coeff (2 + 0) _ = _; rw [coeff_X_pow_mul_add, coeff_fgUS, fgUCoeff_zero, map_one]; ring
  have d3 : PowerSeries.coeff 3 (fgD a2 a4 a6) = 0 := by rw [hcD 3]; change 0 - varX * PowerSeries.coeff (2 + 1) _ = _; rw [coeff_X_pow_mul_add, coeff_fgUS, fgUCoeff_one, map_zero]; ring
  have d4 : PowerSeries.coeff 4 (fgD a2 a4 a6) = -(varX * algebraMap K CR a2) := by rw [hcD 4]; change 0 - varX * PowerSeries.coeff (2 + 2) _ = _; rw [coeff_X_pow_mul_add, coeff_fgUS, fgUCoeff_two]; ring
  have n0 : PowerSeries.coeff 0 (fgN a2 a4 a6) = -1 := by simp [fgN, mul_assoc]
  have n1 : PowerSeries.coeff 1 (fgN a2 a4 a6) = 0 := by rw [hcN 1, coeff_X_pow_mul_eq_zero (by omega)]; simp
  have n2 : PowerSeries.coeff 2 (fgN a2 a4 a6) = 0 := by rw [hcN 2, coeff_X_pow_mul_eq_zero (by omega)]; simp
  have n3 : PowerSeries.coeff 3 (fgN a2 a4 a6) = -varY := by rw [hcN 3]; change -(0 + varY * PowerSeries.coeff (3 + 0) _) = _; rw [coeff_X_pow_mul_add, coeff_fgUS, fgUCoeff_zero, map_one]; ring
  have n4 : PowerSeries.coeff 4 (fgN a2 a4 a6) = 0 := by rw [hcN 4]; change -(0 + varY * PowerSeries.coeff (3 + 1) _) = _; rw [coeff_X_pow_mul_add, coeff_fgUS, fgUCoeff_one, map_zero]; ring
  have hmul := fgL_mul_fgD a2 a4 a6
  have h0 : PowerSeries.coeff 0 (fgL a2 a4 a6) = -1 := by have := congrArg (PowerSeries.coeff 0) hmul; rw [coeff_mul_0, d0, n0] at this; linear_combination this
  have h1 : PowerSeries.coeff 1 (fgL a2 a4 a6) = 0 := by have := congrArg (PowerSeries.coeff 1) hmul; rw [coeff_mul_1, d0, d1, n1, h0] at this; linear_combination this
  have h2 : PowerSeries.coeff 2 (fgL a2 a4 a6) = -varX := by have := congrArg (PowerSeries.coeff 2) hmul; rw [coeff_mul_2, d0, d1, d2, n2, h0, h1] at this; linear_combination this
  have h3 : PowerSeries.coeff 3 (fgL a2 a4 a6) = -varY := by have := congrArg (PowerSeries.coeff 3) hmul; rw [coeff_mul_3, d0, d1, d2, d3, n3, h0, h1, h2] at this; linear_combination this
  have h4 : PowerSeries.coeff 4 (fgL a2 a4 a6) = -(varX ^ 2 + varX * algebraMap K CR a2) := by have := congrArg (PowerSeries.coeff 4) hmul; rw [coeff_mul_4, d0, d1, d2, d3, d4, n4, h0, h1, h2, h3] at this; linear_combination this
  exact ⟨h0, h1, h2, h3, h4⟩
lemma coeff_fgUSInv_low : PowerSeries.coeff 0 (fgUSInv a2 a4 a6) = 1 ∧ PowerSeries.coeff 1 (fgUSInv a2 a4 a6) = 0 ∧ PowerSeries.coeff 2 (fgUSInv a2 a4 a6) = -algebraMap K CR a2 ∧
    PowerSeries.coeff 3 (fgUSInv a2 a4 a6) = 0 ∧
    PowerSeries.coeff 4 (fgUSInv a2 a4 a6) = -algebraMap K CR a4 := by
  have hmul := fgUSInv_mul a2 a4 a6
  have u0 : PowerSeries.coeff 0 (fgUS a2 a4 a6) = 1 := by rw [coeff_fgUS, fgUCoeff_zero, map_one]
  have u1 : PowerSeries.coeff 1 (fgUS a2 a4 a6) = 0 := by rw [coeff_fgUS, fgUCoeff_one, map_zero]
  have u2 : PowerSeries.coeff 2 (fgUS a2 a4 a6) = algebraMap K CR a2 := by rw [coeff_fgUS, fgUCoeff_two]
  have u3 : PowerSeries.coeff 3 (fgUS a2 a4 a6) = 0 := by rw [coeff_fgUS, fgUCoeff_three, map_zero]
  have u4 : PowerSeries.coeff 4 (fgUS a2 a4 a6) = (algebraMap K CR a2) ^ 2 + algebraMap K CR a4 := by rw [coeff_fgUS, fgUCoeff_four, map_add, map_pow]
  have h0 : PowerSeries.coeff 0 (fgUSInv a2 a4 a6) = 1 := by have := congrArg (PowerSeries.coeff 0) hmul; rw [coeff_mul_0, u0] at this; simpa using this
  have h1 : PowerSeries.coeff 1 (fgUSInv a2 a4 a6) = 0 := by have := congrArg (PowerSeries.coeff 1) hmul; rw [coeff_mul_1, u0, u1, h0] at this; simpa [PowerSeries.coeff_one] using this
  have h2 : PowerSeries.coeff 2 (fgUSInv a2 a4 a6) = -algebraMap K CR a2 := by
    have := congrArg (PowerSeries.coeff 2) hmul; rw [coeff_mul_2, u0, u1, u2, h0, h1] at this; simp only [PowerSeries.coeff_one, OfNat.ofNat_ne_zero, ↓reduceIte] at this; linear_combination this
  have h3 : PowerSeries.coeff 3 (fgUSInv a2 a4 a6) = 0 := by
    have := congrArg (PowerSeries.coeff 3) hmul; rw [coeff_mul_3, u0, u1, u2, u3, h0, h1, h2] at this; simp only [PowerSeries.coeff_one, OfNat.ofNat_ne_zero, ↓reduceIte] at this; linear_combination this
  have h4 : PowerSeries.coeff 4 (fgUSInv a2 a4 a6) = -algebraMap K CR a4 := by
    have := congrArg (PowerSeries.coeff 4) hmul; rw [coeff_mul_4, u0, u1, u2, u3, u4, h0, h1, h2, h3] at this; simp only [PowerSeries.coeff_one, OfNat.ofNat_ne_zero, ↓reduceIte] at this; linear_combination this
  exact ⟨h0, h1, h2, h3, h4⟩
lemma coeff_fgZ2X_low : PowerSeries.coeff 0 (fgZ2X a2 a4 a6) = 0 ∧ PowerSeries.coeff 1 (fgZ2X a2 a4 a6) = 0 ∧
    PowerSeries.coeff 2 (fgZ2X a2 a4 a6) = varX ∧ PowerSeries.coeff 3 (fgZ2X a2 a4 a6) = (2 : K) • varY ∧
    PowerSeries.coeff 4 (fgZ2X a2 a4 a6) = ofPoly (derivative gC) := by
  obtain ⟨l0, l1, l2, l3, l4⟩ := coeff_fgL_low a2 a4 a6; obtain ⟨u0, u1, u2, u3, u4⟩ := coeff_fgUSInv_low a2 a4 a6
  have hc : ∀ n : ℕ, PowerSeries.coeff n (fgZ2X a2 a4 a6) = PowerSeries.coeff n (fgL a2 a4 a6 * fgL a2 a4 a6) - PowerSeries.coeff n (fgUSInv a2 a4 a6) -
        (varX + algebraMap K CR a2) * (if n = 2 then 1 else 0) := fun n => by
    rw [fgZ2X, pow_two, map_sub, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hc 0, coeff_mul_0, l0, u0]; simp
  · rw [hc 1, coeff_mul_1, l0, l1, u1]; simp
  · rw [hc 2, coeff_mul_2, l0, l1, l2, u2]; simp
  · rw [hc 3, coeff_mul_3, l0, l1, l2, l3, u3]; apply CubicRing.ext; · simp
    · simp [map_ofNat]; ring
  · rw [hc 4, coeff_mul_4, l0, l1, l2, l3, l4, u4, cubicPoly_derivative]; apply CubicRing.ext
    · simp [ofPoly, pow_two, map_mul, map_ofNat]; ring
    · simp [ofPoly, pow_two]
lemma X_sq_mul_fgX : PowerSeries.X ^ 2 * fgX a2 a4 a6 = fgZ2X a2 a4 a6 := by
  obtain ⟨h0, h1, _, _, _⟩ := coeff_fgZ2X_low a2 a4 a6; unfold fgX; rw [pow_two, mul_assoc, X_mul_divX_of_coeff_zero (by simpa using h1), X_mul_divX_of_coeff_zero h0]
lemma coeff_fgX_0 : PowerSeries.coeff 0 (fgX a2 a4 a6) = varX := by simpa [fgX] using (coeff_fgZ2X_low a2 a4 a6).2.2.1
lemma coeff_fgX_1 : PowerSeries.coeff 1 (fgX a2 a4 a6) = (2 : K) • varY := by simpa [fgX] using (coeff_fgZ2X_low a2 a4 a6).2.2.2.1
lemma coeff_fgX_2 : PowerSeries.coeff 2 (fgX a2 a4 a6) = ofPoly (derivative gC) := by simpa [fgX] using (coeff_fgZ2X_low a2 a4 a6).2.2.2.2
lemma X_mul_fgY : PowerSeries.X * fgY a2 a4 a6 = fgZY a2 a4 a6 := by
  unfold fgY; apply X_mul_divX_of_coeff_zero; rw [fgZY, map_sub, coeff_mul_0, coeff_mul_0, map_sub, coeff_fgX_0]; simp [PowerSeries.coeff_X]
lemma coeff_fgY_0 : PowerSeries.coeff 0 (fgY a2 a4 a6) = varY := by
  have h := congrArg (PowerSeries.coeff 1) (X_mul_fgY a2 a4 a6); rw [coeff_X_mul_eq] at h; rw [h, fgZY, map_sub, coeff_mul_1, coeff_mul_1]
  obtain ⟨l0, l1, _, _, _⟩ := coeff_fgL_low a2 a4 a6; simp only [map_neg, map_sub, l0, l1, coeff_fgX_0, coeff_fgX_1, PowerSeries.coeff_C, PowerSeries.coeff_X]; apply CubicRing.ext
  · simp
  · simp [map_ofNat]; ring
/-- **Headline Theorem (Section 2)**: The denominator-free formal-group translation `(fgX, fgY)`
satisfies `fgY^2 = g(fgX)` identically in `PowerSeries (CubicRing K g)`. -/
theorem fgY_sq_eq_eval_fgX : (fgY a2 a4 a6) ^ 2 = (fgX a2 a4 a6) ^ 3 + PowerSeries.C (algebraMap K CR a2) * (fgX a2 a4 a6) ^ 2 +
      PowerSeries.C (algebraMap K CR a4) * fgX a2 a4 a6 + PowerSeries.C (algebraMap K CR a6) := by
  have h1 : (PowerSeries.C (varY (K := K) (g := gC))) ^ 2 = (PowerSeries.C varX) ^ 3 + PowerSeries.C (algebraMap K CR a2) * (PowerSeries.C varX) ^ 2 +
      PowerSeries.C (algebraMap K CR a4) * PowerSeries.C varX + PowerSeries.C (algebraMap K CR a6) := by
    simp only [← map_pow, ← map_mul, ← map_add]; congr 1; rw [varY_sq, ofPoly_eq_aeval_varX]; unfold cubicPoly; simp; ring
  have h2 : fgUS a2 a4 a6 = 1 + PowerSeries.C (algebraMap K CR a2) * (PowerSeries.X ^ 2 * fgUS a2 a4 a6) + PowerSeries.C (algebraMap K CR a4) * (PowerSeries.X ^ 2 * fgUS a2 a4 a6) ^ 2 +
      PowerSeries.C (algebraMap K CR a6) * (PowerSeries.X ^ 2 * fgUS a2 a4 a6) ^ 3 := by
    have hu := congrArg (PowerSeries.map (algebraMap K CR)) (fgU_eq a2 a4 a6); simp only [map_add, map_mul, map_pow, map_one, PowerSeries.map_C, PowerSeries.map_X] at hu
    change fgUS a2 a4 a6 = 1 + PowerSeries.C (algebraMap K CR a2) * PowerSeries.X ^ 2 * fgUS a2 a4 a6 + PowerSeries.C (algebraMap K CR a4) * PowerSeries.X ^ 4 * (fgUS a2 a4 a6) ^ 2 +
      PowerSeries.C (algebraMap K CR a6) * PowerSeries.X ^ 6 * (fgUS a2 a4 a6) ^ 3 at hu
    conv_lhs => rw [hu]
    ring
  have h3 : fgL a2 a4 a6 * (1 - PowerSeries.C varX * (PowerSeries.X ^ 2 * fgUS a2 a4 a6)) = -(1 + PowerSeries.C varY * PowerSeries.X * (PowerSeries.X ^ 2 * fgUS a2 a4 a6)) := by
    have hL := fgL_mul_fgD a2 a4 a6
    have hd : fgD a2 a4 a6 = 1 - PowerSeries.C varX * (PowerSeries.X ^ 2 * fgUS a2 a4 a6) := by unfold fgD; ring
    have hn : fgN a2 a4 a6 = -(1 + PowerSeries.C varY * PowerSeries.X * (PowerSeries.X ^ 2 * fgUS a2 a4 a6)) := by unfold fgN; ring
    rw [← hd, ← hn, hL]
  have h4 : (PowerSeries.X ^ 2 * fgUS a2 a4 a6) * fgX a2 a4 a6 = (fgL a2 a4 a6) ^ 2 * fgUS a2 a4 a6 - 1 -
        (PowerSeries.C varX + PowerSeries.C (algebraMap K CR a2)) * (PowerSeries.X ^ 2 * fgUS a2 a4 a6) := by
    have hx := congrArg (· * fgUS a2 a4 a6) (X_sq_mul_fgX a2 a4 a6); simp only [fgZ2X, sub_mul, fgUSInv_mul, map_add] at hx
    rw [show (PowerSeries.X ^ 2 * fgUS a2 a4 a6) * fgX a2 a4 a6 = PowerSeries.X ^ 2 * fgX a2 a4 a6 * fgUS a2 a4 a6 by ring, hx]; ring
  have h5 : PowerSeries.X * fgY a2 a4 a6 = -fgL a2 a4 a6 * (fgX a2 a4 a6 - PowerSeries.C varX) - PowerSeries.X * PowerSeries.C varY := by rw [X_mul_fgY]; unfold fgZY; ring
  have hcl := chord_tangent_cleared_identity _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5
  have hD : 1 - PowerSeries.C varX * (PowerSeries.X ^ 2 * fgUS a2 a4 a6) = fgD a2 a4 a6 := by unfold fgD; ring
  rw [hD] at hcl; have hcl1 := eq_zero_of_mul_left_inv (fgDInv_mul a2 a4 a6) hcl
  have hcl1' : PowerSeries.X ^ 8 * (fgUS a2 a4 a6 ^ 3 * (fgX a2 a4 a6 ^ 3 + PowerSeries.C (algebraMap K CR a2) * fgX a2 a4 a6 ^ 2 + PowerSeries.C (algebraMap K CR a4) * fgX a2 a4 a6 +
      PowerSeries.C (algebraMap K CR a6) - fgY a2 a4 a6 ^ 2)) = PowerSeries.X ^ 8 * 0 := by
    rw [hcl1, mul_zero]
  have hcl2 := X_pow_mul_cancel 8 hcl1'
  have hu3 : (fgUSInv a2 a4 a6) ^ 3 * (fgUS a2 a4 a6) ^ 3 = 1 := by rw [← mul_pow, fgUSInv_mul, one_pow]
  exact (sub_eq_zero.mp (eq_zero_of_mul_left_inv hu3 hcl2)).symm
lemma fgY_sq_eq_aeval_gC : (fgY a2 a4 a6) ^ 2 = Polynomial.aeval (fgX a2 a4 a6) gC := by
  rw [fgY_sq_eq_eval_fgX]; change _ = Polynomial.aeval (fgX a2 a4 a6) (Polynomial.X ^ 3 + (Polynomial.C a2 * Polynomial.X ^ 2 + Polynomial.C a4 * Polynomial.X + Polynomial.C a6))
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, algebraMap_K_ps]; ring
/-- Weighted-degree growth predicate `∀ k, wdeg (coeff k s) ≤ c + k`. -/
def HasWdegBound (s : PowerSeries CR) (c : ℕ) : Prop := ∀ k : ℕ, wdeg (PowerSeries.coeff k s) ≤ c + k
lemma hasWdegBound_add {s t : PowerSeries CR} {c : ℕ} (hs : HasWdegBound a2 a4 a6 s c) (ht : HasWdegBound a2 a4 a6 t c) : HasWdegBound a2 a4 a6 (s + t) c := fun k => by
  rw [map_add]; exact le_trans (wdeg_add_le _ _) (max_le (hs k) (ht k))
lemma hasWdegBound_neg {s : PowerSeries CR} {c : ℕ} (hs : HasWdegBound a2 a4 a6 s c) : HasWdegBound a2 a4 a6 (-s) c := fun k => by rw [map_neg, wdeg_neg]; exact hs k
lemma hasWdegBound_sub {s t : PowerSeries CR} {c : ℕ} (hs : HasWdegBound a2 a4 a6 s c) (ht : HasWdegBound a2 a4 a6 t c) : HasWdegBound a2 a4 a6 (s - t) c := by
  rw [sub_eq_add_neg]; exact hasWdegBound_add a2 a4 a6 hs (hasWdegBound_neg a2 a4 a6 ht)
lemma hasWdegBound_mul {s t : PowerSeries CR} {c1 c2 : ℕ} (hs : HasWdegBound a2 a4 a6 s c1) (ht : HasWdegBound a2 a4 a6 t c2) : HasWdegBound a2 a4 a6 (s * t) (c1 + c2) := fun k => by
  rw [PowerSeries.coeff_mul]; refine wdeg_sum_le _ _ _ fun p hp => ?_; have := Finset.mem_antidiagonal.mp hp
  have := wdeg_mul_le (cubicPoly_monic a2 a4 a6) (cubicPoly_natDegree a2 a4 a6) (PowerSeries.coeff p.1 s) (PowerSeries.coeff p.2 t); have := hs p.1; have := ht p.2; omega
lemma hasWdegBound_inv {s sinv : PowerSeries CR} (hmul : s * sinv = 1) (h0 : PowerSeries.coeff 0 s = 1) (hb : HasWdegBound a2 a4 a6 s 0) : HasWdegBound a2 a4 a6 sinv 0 := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      have h0' := congrArg (PowerSeries.coeff 0) hmul; rw [coeff_mul_0, h0, one_mul] at h0'; simp [h0']
    | succ k =>
      have hk := congrArg (PowerSeries.coeff (k + 1)) hmul; rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ'] at hk
      simp only [Nat.sub_zero, h0, one_mul, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte] at hk
      rw [eq_neg_of_add_eq_zero_right hk, wdeg_neg]; refine wdeg_sum_le _ _ _ fun i hi => ?_; have := Finset.mem_range.mp hi
      have := wdeg_mul_le (cubicPoly_monic a2 a4 a6) (cubicPoly_natDegree a2 a4 a6) (PowerSeries.coeff (i + 1) s) (PowerSeries.coeff (k + 1 - (i + 1)) sinv)
      have := hb (i + 1); have := ih (k + 1 - (i + 1)) (by omega); omega
lemma hasWdegBound_fgX_and_fgY : HasWdegBound a2 a4 a6 (fgX a2 a4 a6) 2 ∧ HasWdegBound a2 a4 a6 (fgY a2 a4 a6) 3 := by
  have h1 : HasWdegBound a2 a4 a6 (1 : PowerSeries CR) 0 := fun k => by cases k <;> simp
  have hUS : HasWdegBound a2 a4 a6 (fgUS a2 a4 a6) 0 := fun k => by rw [coeff_fgUS, wdeg_algebraMap]; omega
  have hX2 : HasWdegBound a2 a4 a6 (PowerSeries.C varX * PowerSeries.X ^ 2) 0 := fun k => by
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]; by_cases hk : k = 2 <;> simp [hk, wdeg_varX]
  have hD : HasWdegBound a2 a4 a6 (fgD a2 a4 a6) 0 := hasWdegBound_sub a2 a4 a6 h1 (hasWdegBound_mul a2 a4 a6 hX2 hUS)
  have hY3 : HasWdegBound a2 a4 a6 (PowerSeries.C varY * PowerSeries.X ^ 3) 0 := fun k => by
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]; by_cases hk : k = 3 <;> simp [hk, wdeg_varY]
  have hL : HasWdegBound a2 a4 a6 (fgL a2 a4 a6) 0 := by
    have hN := hasWdegBound_neg a2 a4 a6 (hasWdegBound_add a2 a4 a6 h1 (hasWdegBound_mul a2 a4 a6 hY3 hUS))
    exact hasWdegBound_mul a2 a4 a6 hN (hasWdegBound_inv a2 a4 a6 (fgD_mul_inv a2 a4 a6) (coeff_fgD_0 a2 a4 a6) hD)
  have hX : HasWdegBound a2 a4 a6 (fgX a2 a4 a6) 2 := by
    have hL2 : HasWdegBound a2 a4 a6 ((fgL a2 a4 a6) ^ 2) 0 := by rw [pow_two]; exact hasWdegBound_mul a2 a4 a6 hL hL
    have hui := hasWdegBound_inv a2 a4 a6 (fgUS_mul_inv a2 a4 a6) (by rw [coeff_fgUS, fgUCoeff_zero, map_one]) hUS
    have hlin : HasWdegBound a2 a4 a6 (PowerSeries.C (varX + algebraMap K CR a2) * PowerSeries.X ^ 2) 0 := fun k => by
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]; by_cases hk : k = 2
      · subst hk; simpa using le_trans (wdeg_add_le varX (algebraMap K CR a2)) (max_le (by simp [wdeg_varX]) (by simp [wdeg_algebraMap]))
      · simp [hk]
    have hZ2 : HasWdegBound a2 a4 a6 (fgZ2X a2 a4 a6) 0 := hasWdegBound_sub a2 a4 a6 (hasWdegBound_sub a2 a4 a6 hL2 hui) hlin
    intro k; rw [fgX, coeff_divX, coeff_divX]; have := hZ2 (k + 1 + 1); omega
  have hY : HasWdegBound a2 a4 a6 (fgY a2 a4 a6) 3 := by
    have hX0 : HasWdegBound a2 a4 a6 (PowerSeries.C (varX (K := K) (g := gC))) 2 := fun k => by cases k <;> simp [wdeg_varX]
    have hpr : HasWdegBound a2 a4 a6 (-fgL a2 a4 a6 * (fgX a2 a4 a6 - PowerSeries.C varX)) 2 := by
      have := hasWdegBound_mul a2 a4 a6 (hasWdegBound_neg a2 a4 a6 hL) (hasWdegBound_sub a2 a4 a6 hX hX0); rw [zero_add] at this; exact this
    have hY1 : HasWdegBound a2 a4 a6 (PowerSeries.C (varY (K := K) (g := gC)) * PowerSeries.X) 2 := fun k => by
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X]; by_cases hk : k = 1 <;> simp [hk, wdeg_varY]
    have hZY : HasWdegBound a2 a4 a6 (fgZY a2 a4 a6) 2 := hasWdegBound_sub a2 a4 a6 hpr hY1; intro k; rw [fgY, coeff_divX]; have := hZY (k + 1); omega
  exact ⟨hX, hY⟩
/-- The formal-group translation `K`-algebra homomorphism `tau : CR →ₐ[K] CR⟦z⟧`. -/
def tau : CR →ₐ[K] PowerSeries CR where
  toFun u := Polynomial.aeval (fgX a2 a4 a6) u.A + Polynomial.aeval (fgX a2 a4 a6) u.B * fgY a2 a4 a6
  map_one' := by simp
  map_mul' u v := by simp only [mul_A, mul_B, map_add, map_mul, ← fgY_sq_eq_aeval_gC]; ring
  map_zero' := by simp
  map_add' u v := by simp; ring
  commutes' c := by simp
lemma coeff_zero_tau (u : CR) : PowerSeries.coeff 0 (tau a2 a4 a6 u) = u := by
  have haeval : ∀ p : K[X], PowerSeries.constantCoeff (Polynomial.aeval (fgX a2 a4 a6) p) = Polynomial.aeval varX p := by
    intro p; induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n c =>
      simp only [aeval_monomial, map_mul, map_pow, algebraMap_K_ps, PowerSeries.constantCoeff_C]; rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_fgX_0]
  rw [PowerSeries.coeff_zero_eq_constantCoeff]; simp only [tau, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, map_add, map_mul, haeval]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_fgY_0, ← eq_aeval_add_mul_varY]
/-- The `k`-th denominator-free Stepanov/Hasse-Schmidt translation operator `Δ^(k) : CR →ₗ[K] CR`. -/
def Delta (k : ℕ) : CR →ₗ[K] CR := (PowerSeries.coeff k).restrictScalars K |>.comp (tau a2 a4 a6).toLinearMap
@[simp] lemma Delta_apply (k : ℕ) (u : CR) : Delta a2 a4 a6 k u = PowerSeries.coeff k (tau a2 a4 a6 u) := rfl
lemma hasWdegBound_aeval_fgX (p : K[X]) : HasWdegBound a2 a4 a6 (Polynomial.aeval (fgX a2 a4 a6) p) (if p = 0 then 0 else 2 * p.natDegree) := by
  by_cases hp : p = 0; · simp [hp, HasWdegBound]
  simp only [hp, ↓reduceIte]
  have hpow : ∀ i : ℕ, HasWdegBound a2 a4 a6 ((fgX a2 a4 a6) ^ i) (2 * i) := fun i => by
    induction i with
    | zero => intro m; cases m <;> simp
    | succ i ih =>
      rw [pow_succ, show 2 * (i + 1) = 2 * i + 2 by omega]
      exact hasWdegBound_mul a2 a4 a6 ih (hasWdegBound_fgX_and_fgY a2 a4 a6).1
  intro k
  conv_lhs => rw [p.as_sum_range, map_sum, map_sum]
  refine wdeg_sum_le _ _ _ fun i hi => ?_
  have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); rw [aeval_monomial, algebraMap_K_ps, PowerSeries.coeff_C_mul, ← Algebra.smul_def]
  exact le_trans (wdeg_smul_le _ _) (le_trans (hpow i k) (by omega))
/-- **Headline Theorem (Section 2)**: Weighted-degree growth `wdeg (Delta k φ) ≤ wdeg φ + k`. -/
theorem wdeg_Delta_le (k : ℕ) (φ : CR) : wdeg (Delta a2 a4 a6 k φ) ≤ wdeg φ + k := by
  have hA := hasWdegBound_aeval_fgX a2 a4 a6 φ.A
  have hB : HasWdegBound a2 a4 a6 (Polynomial.aeval (fgX a2 a4 a6) φ.B * fgY a2 a4 a6) (if φ.B = 0 then 0 else 2 * φ.B.natDegree + 3) := by
    by_cases h0 : φ.B = 0; · simp [h0, HasWdegBound]
    simp only [h0, ↓reduceIte]; have h1 := hasWdegBound_aeval_fgX a2 a4 a6 φ.B; simp only [h0, ↓reduceIte] at h1
    exact hasWdegBound_mul a2 a4 a6 h1 (hasWdegBound_fgX_and_fgY a2 a4 a6).2
  rw [Delta_apply]; change wdeg (PowerSeries.coeff k (Polynomial.aeval (fgX a2 a4 a6) φ.A + Polynomial.aeval (fgX a2 a4 a6) φ.B * fgY a2 a4 a6)) ≤ wdeg φ + k
  rw [map_add]; refine le_trans (wdeg_add_le _ _) (max_le ?_ ?_)
  · exact le_trans (hA k) (by unfold wdeg; omega)
  · exact le_trans (hB k) (by unfold wdeg; omega)
/-- **Headline Theorem (Section 2)**: Frobenius annihilation for `k < 3^d` in char 3:
`Delta k (φ * ψ^(3^d)) = Delta k φ * ψ^(3^d)`. -/
theorem Delta_mul_frob [CharP K 3] (d : ℕ) {k : ℕ} (hk : k < 3 ^ d) (φ ψ : CR) : Delta a2 a4 a6 k (φ * ψ ^ (3 ^ d)) = Delta a2 a4 a6 k φ * ψ ^ (3 ^ d) := by
  rw [Delta_apply, Delta_apply, map_mul, map_pow, pow_three_pow_eq_C_add_X_pow d (tau a2 a4 a6 ψ)]
  have h0 : PowerSeries.constantCoeff (tau a2 a4 a6 ψ) = ψ := by rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact coeff_zero_tau a2 a4 a6 ψ
  rw [h0, mul_add, map_add, mul_comm (tau a2 a4 a6 φ) (PowerSeries.C (ψ ^ (3 ^ d))), PowerSeries.coeff_C_mul, mul_comm (ψ ^ (3 ^ d))]
  have hz : PowerSeries.coeff k (tau a2 a4 a6 φ * (PowerSeries.X ^ (3 ^ d) * (divX (tau a2 a4 a6 ψ)) ^ (3 ^ d))) = 0 := by
    rw [← mul_assoc, mul_comm (tau a2 a4 a6 φ), mul_assoc]; exact coeff_X_pow_mul_eq_zero hk _
  rw [hz, add_zero]
/-- Combined involution `conjNegZ`: applies `conj` on `CubicRing` coeffs and `z ↦ -z`. -/
def conjNegZ : PowerSeries CR →+* PowerSeries CR := negZ.comp (PowerSeries.map conjHom)
@[simp] lemma coeff_conjNegZ (s : PowerSeries CR) (n : ℕ) : PowerSeries.coeff n (conjNegZ a2 a4 a6 s) = (-1 : CR) ^ n * conj (PowerSeries.coeff n s) := by simp [conjNegZ]
lemma conjNegZ_fgX_and_fgY : conjNegZ a2 a4 a6 (fgX a2 a4 a6) = fgX a2 a4 a6 ∧ conjNegZ a2 a4 a6 (fgY a2 a4 a6) = -fgY a2 a4 a6 := by
  have hX : conjNegZ a2 a4 a6 PowerSeries.X = -PowerSeries.X := by simp [conjNegZ, PowerSeries.map_X]
  have hCX : conjNegZ a2 a4 a6 (PowerSeries.C varX) = PowerSeries.C varX := by simp [conjNegZ, PowerSeries.map_C]
  have hCY : conjNegZ a2 a4 a6 (PowerSeries.C varY) = -PowerSeries.C varY := by simp [conjNegZ, PowerSeries.map_C]
  have hUS : conjNegZ a2 a4 a6 (fgUS a2 a4 a6) = fgUS a2 a4 a6 := by
    apply PowerSeries.ext; intro n; simp only [coeff_conjNegZ, coeff_fgUS]
    have hc : conj (algebraMap K CR (fgUCoeff a2 a4 a6 n)) = algebraMap K CR (fgUCoeff a2 a4 a6 n) := by apply CubicRing.ext <;> simp [conj]
    rw [hc]; rcases Nat.even_or_odd n with ⟨k, rfl⟩ | hodd
    · rw [← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    · rw [fgUCoeff_odd a2 a4 a6 n hodd, map_zero, mul_zero]
  have hD : conjNegZ a2 a4 a6 (fgD a2 a4 a6) = fgD a2 a4 a6 := by unfold fgD; simp only [map_sub, map_one, map_mul, map_pow, hUS, hX, hCX, neg_sq]
  have hN : conjNegZ a2 a4 a6 (fgN a2 a4 a6) = fgN a2 a4 a6 := by unfold fgN; simp only [map_neg, map_add, map_one, map_mul, map_pow, hUS, hX, hCY]; ring
  have hL : conjNegZ a2 a4 a6 (fgL a2 a4 a6) = fgL a2 a4 a6 := by
    have h1 : fgD a2 a4 a6 * (conjNegZ a2 a4 a6 (fgL a2 a4 a6) - fgL a2 a4 a6) = 0 := by
      rw [mul_sub, mul_comm (fgD a2 a4 a6) (fgL a2 a4 a6), fgL_mul_fgD]
      conv_lhs => rw [← hD]
      rw [← map_mul, mul_comm (fgD a2 a4 a6), fgL_mul_fgD, hN, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_mul_left_inv (fgDInv_mul a2 a4 a6) h1)
  have hui : conjNegZ a2 a4 a6 (fgUSInv a2 a4 a6) = fgUSInv a2 a4 a6 := by
    have h1 : fgUS a2 a4 a6 * (conjNegZ a2 a4 a6 (fgUSInv a2 a4 a6) - fgUSInv a2 a4 a6) = 0 := by
      rw [mul_sub, fgUS_mul_inv]; conv_lhs => rw [← hUS]; rw [← map_mul, fgUS_mul_inv, map_one, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_mul_left_inv (fgUSInv_mul a2 a4 a6) h1)
  have hfgX : conjNegZ a2 a4 a6 (fgX a2 a4 a6) = fgX a2 a4 a6 := by
    have hZ2 : conjNegZ a2 a4 a6 (fgZ2X a2 a4 a6) = fgZ2X a2 a4 a6 := by
      unfold fgZ2X
      have hC : conjNegZ a2 a4 a6 (PowerSeries.C (varX + algebraMap K CR a2)) = PowerSeries.C (varX + algebraMap K CR a2) := by
        simp only [conjNegZ, RingHom.comp_apply, PowerSeries.map_C, negZ_C]; congr 1; apply CubicRing.ext <;> simp [conj]
      simp only [map_sub, map_pow, map_mul, hL, hui, hX, hC, neg_sq]
    apply X_pow_mul_cancel 2
    calc PowerSeries.X ^ 2 * conjNegZ a2 a4 a6 (fgX a2 a4 a6) = conjNegZ a2 a4 a6 (PowerSeries.X ^ 2 * fgX a2 a4 a6) := by simp only [map_mul, map_pow, hX, neg_sq]
      _ = PowerSeries.X ^ 2 * fgX a2 a4 a6 := by rw [X_sq_mul_fgX, hZ2]
  have hfgY : conjNegZ a2 a4 a6 (fgY a2 a4 a6) = -fgY a2 a4 a6 := by
    have hZY : conjNegZ a2 a4 a6 (fgZY a2 a4 a6) = fgZY a2 a4 a6 := by unfold fgZY; simp only [map_sub, map_neg, map_mul, hL, hfgX, hCX, hCY, hX]; ring
    apply X_mul_cancel
    calc PowerSeries.X * conjNegZ a2 a4 a6 (fgY a2 a4 a6) = -conjNegZ a2 a4 a6 (PowerSeries.X * fgY a2 a4 a6) := by simp only [map_mul, hX]; ring
      _ = PowerSeries.X * (-fgY a2 a4 a6) := by rw [X_mul_fgY, hZY, mul_neg, X_mul_fgY]
  exact ⟨hfgX, hfgY⟩
lemma tau_mul_conjNegZ_tau (φ : CR) : tau a2 a4 a6 φ * conjNegZ a2 a4 a6 (tau a2 a4 a6 φ) = Polynomial.aeval (fgX a2 a4 a6) (normPoly φ) := by
  obtain ⟨hfgX, hfgY⟩ := conjNegZ_fgX_and_fgY a2 a4 a6
  have hcomp : ∀ p : K[X], conjNegZ a2 a4 a6 (Polynomial.aeval (fgX a2 a4 a6) p) = Polynomial.aeval (fgX a2 a4 a6) p := by
    intro p; induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n c =>
      simp only [aeval_monomial, map_mul, map_pow, hfgX, algebraMap_K_ps]
      have hc : conjNegZ a2 a4 a6 (PowerSeries.C (algebraMap K CR c)) = PowerSeries.C (algebraMap K CR c) := by
        simp only [conjNegZ, RingHom.comp_apply, PowerSeries.map_C, negZ_C]; congr 1; apply CubicRing.ext <;> simp [conj]
      rw [hc]
  change (Polynomial.aeval (fgX a2 a4 a6) φ.A + Polynomial.aeval (fgX a2 a4 a6) φ.B * fgY a2 a4 a6) * conjNegZ a2 a4 a6 (Polynomial.aeval (fgX a2 a4 a6) φ.A +
      Polynomial.aeval (fgX a2 a4 a6) φ.B * fgY a2 a4 a6) = _
  simp only [map_add, map_mul, hcomp, hfgY, normPoly, map_sub, map_pow, ← fgY_sq_eq_aeval_gC]; ring
end TranslationSeries
end FormalGroupSeries

/-! ## Section 3: Triangular Counting Identity & Existence of Nonzero Auxiliary Polynomial `Φ` -/
section StepanovAuxPoly
/-- Index set of realizable weighted degrees `≤ D`: `{0, 2, 3, ..., D}`. -/
def orders (D : ℕ) : Finset ℕ := (Finset.range (D + 1)).erase 1
lemma mem_orders_iff {D m : ℕ} : m ∈ orders D ↔ m ≤ D ∧ m ≠ 1 := by simp [orders, Finset.mem_erase, Finset.mem_range]; omega
lemma card_orders {D : ℕ} (hD : 1 ≤ D) : (orders D).card = D := by rw [orders, Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]; omega
/-- Upper bound on `a` per Frobenius layer `b`, with top-row truncation `a ≤ R^2` at `b = R + 1`. -/
def amax (q R b : ℕ) : ℕ := if b = R + 1 then R ^ 2 else q - 1 - b
def varIdx (q R : ℕ) : Finset (Σ _ : ℕ, ℕ) := (orders (R + 1)).sigma fun b => orders (amax q R b)
def eqIdx (q R : ℕ) : Finset (Σ _ : ℕ, ℕ) := (Finset.range R).sigma fun k => orders (q - 1 + k)
lemma two_mul_sum_sub_range (M m : ℕ) (hm : m ≤ M) : 2 * ∑ b ∈ Finset.range (m + 1), (M - b) = 2 * (m + 1) * M - (m + 1) * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih (by omega)]
    have h1 : (m + 1) * m ≤ 2 * (m + 1) * M := by nlinarith
    have h2 : (m + 1 + 1) * (m + 1) ≤ 2 * (m + 1 + 1) * M := by nlinarith
    zify [h1, h2, show m + 1 ≤ M by omega]; ring
/-- **Headline Theorem (Section 3)**: Exact triangular counting identity `unk = eqs + 1`. -/
theorem card_varIdx_eq_card_eqIdx_add_one {q R : ℕ} (hR : 2 ≤ R) (hRq : R ^ 2 + R ≤ q - 2) : (varIdx q R).card = (eqIdx q R).card + 1 := by
  have hR6 : 6 ≤ R ^ 2 + R := by nlinarith
  have hq : 8 ≤ q := by omega
  have heq_card : (eqIdx q R).card = ∑ k ∈ Finset.range R, (q - 1 + k) := by rw [eqIdx, Finset.card_sigma]; exact Finset.sum_congr rfl fun k _ => card_orders (by omega)
  have h2eq : 2 * (eqIdx q R).card = 2 * R * (q - 1) + R * (R - 1) := by
    rw [heq_card, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      mul_add, mul_comm 2 (∑ x ∈ Finset.range R, x), Finset.sum_range_id_mul_two]; ring
  have hvar_card : (varIdx q R).card = ∑ b ∈ orders (R + 1), amax q R b := by
    rw [varIdx, Finset.card_sigma]; refine Finset.sum_congr rfl fun b hb => card_orders ?_; have hb' := mem_orders_iff.mp hb; unfold amax; split_ifs
    · nlinarith
    · have : R + 2 ≤ R ^ 2 + R := by nlinarith
      omega
  have hR1_mem : R + 1 ∈ orders (R + 1) := mem_orders_iff.mpr ⟨le_rfl, by omega⟩
  have hsplit : ∑ b ∈ orders (R + 1), amax q R b = R ^ 2 + ∑ b ∈ (orders (R + 1)).erase (R + 1), (q - 1 - b) := by
    rw [← Finset.add_sum_erase _ _ hR1_mem]; simp only [amax, ↓reduceIte]; congr 1
    refine Finset.sum_congr rfl fun b hb => by simp [Finset.mem_erase.mp hb |>.1]
  have herase : (orders (R + 1)).erase (R + 1) = (Finset.range (R + 1)).erase 1 := by ext b; simp only [Finset.mem_erase, mem_orders_iff, Finset.mem_range]; omega
  have h1_mem : 1 ∈ Finset.range (R + 1) := Finset.mem_range.mpr (by omega)
  have hsum_er : (q - 2) + ∑ b ∈ (Finset.range (R + 1)).erase 1, (q - 1 - b) = ∑ b ∈ Finset.range (R + 1), (q - 1 - b) := by
    simpa [show q - 1 - 1 = q - 2 by omega] using Finset.add_sum_erase (Finset.range (R + 1)) (fun b => q - 1 - b) h1_mem
  have hRq1 : R ≤ q - 1 := by have : R ≤ R ^ 2 + R := Nat.le_add_left _ _; omega
  have h2sum := two_mul_sum_sub_range (q - 1) R hRq1
  have hle2 : (R + 1) * R ≤ 2 * (R + 1) * (q - 1) := by nlinarith
  have hz : (2 * (varIdx q R).card : ℤ) = 2 * ((eqIdx q R).card + 1) := by
    have h2eq_z : (2 * (eqIdx q R).card : ℤ) = 2 * R * (q - 1) + R * (R - 1) := by zify [show 1 ≤ q by omega, show 1 ≤ R by omega] at h2eq; exact h2eq
    have h2sum_z : (2 * (∑ b ∈ Finset.range (R + 1), (q - 1 - b) : ℕ) : ℤ) = 2 * (R + 1) * (q - 1) - (R + 1) * R := by zify [hle2, show 1 ≤ q by omega] at h2sum; simpa using h2sum
    have hsum_er_z : ((q - 2 : ℕ) : ℤ) + (∑ b ∈ (Finset.range (R + 1)).erase 1, (q - 1 - b) : ℕ) = (∑ b ∈ Finset.range (R + 1), (q - 1 - b) : ℕ) := by exact_mod_cast hsum_er
    have hvar_z : ((varIdx q R).card : ℤ) = (R : ℤ) ^ 2 + (∑ b ∈ (Finset.range (R + 1)).erase 1, (q - 1 - b) : ℕ) := by rw [hvar_card, hsplit, herase]; push_cast; rfl
    have hq2_z : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := by omega
    linarith
  omega
/-- **Headline Theorem (Section 3)**: Strictly more unknowns than equations (`eqs < unk`). -/
theorem card_unknowns_gt_card_eqs {q R : ℕ} (hR : 2 ≤ R) (hRq : R ^ 2 + R ≤ q - 2) : (eqIdx q R).card < (varIdx q R).card := by rw [card_varIdx_eq_card_eqIdx_add_one hR hRq]; omega
section AuxPolyConstruction
variable {K : Type*} [Field K] (a2 a4 a6 : K)
local notation "gC" => cubicPoly a2 a4 a6
local notation "CR" => CubicRing K (cubicPoly a2 a4 a6)
def basisEl (m : ℕ) : CR := if m % 2 = 0 then ⟨Polynomial.X ^ (m / 2), 0⟩ else ⟨0, Polynomial.X ^ ((m - 3) / 2)⟩
lemma basisEl_ne_zero_and_wdeg {m : ℕ} (hm : m ≠ 1) : basisEl (K := K) a2 a4 a6 m ≠ 0 ∧ wdeg (basisEl (K := K) a2 a4 a6 m) = m := by
  unfold basisEl; split_ifs with hev
  · have hne : (Polynomial.X ^ (m / 2) : K[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
    exact ⟨fun h => hne (congrArg CubicRing.A h), by unfold wdeg; simp [hne]; omega⟩
  · have hne : (Polynomial.X ^ ((m - 3) / 2) : K[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
    exact ⟨fun h => hne (congrArg CubicRing.B h), by unfold wdeg; simp [hne]; omega⟩
def wcoeff (m : ℕ) : CR →ₗ[K] K where
  toFun u := if m % 2 = 0 then u.A.coeff (m / 2) else u.B.coeff ((m - 3) / 2)
  map_add' u v := by split_ifs <;> simp
  map_smul' c u := by split_ifs <;> simp
lemma eq_zero_of_wdeg_le_of_wcoeff_eq_zero {D : ℕ} {u : CR} (hD : wdeg u ≤ D) (hc : ∀ m ∈ orders D, wcoeff a2 a4 a6 m u = 0) : u = 0 := by
  apply CubicRing.ext
  · ext j; simp only [zero_A, coeff_zero]
    by_cases hA : u.A = 0; · simp [hA]
    by_cases hj : j ≤ u.A.natDegree
    · have h0 := hc (2 * j) (mem_orders_iff.mpr ⟨by unfold wdeg at hD; simp [hA] at hD; omega, by omega⟩)
      simpa [wcoeff, show (2 * j) % 2 = 0 by omega, show 2 * j / 2 = j by omega] using h0
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · ext j; simp only [zero_B, coeff_zero]
    by_cases hB : u.B = 0; · simp [hB]
    by_cases hj : j ≤ u.B.natDegree
    · have h0 := hc (2 * j + 3) (mem_orders_iff.mpr ⟨by unfold wdeg at hD; simp [hB] at hD; omega, by omega⟩)
      simpa [wcoeff, show (2 * j + 3) % 2 ≠ 0 by omega, show (2 * j + 3 - 3) / 2 = j by omega] using h0
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
def stepanovMap (q R : ℕ) : (varIdx q R → K) →ₗ[K] (eqIdx q R → K) where
  toFun c e := wcoeff a2 a4 a6 e.1.2 (∑ p : varIdx q R, c p • (Delta a2 a4 a6 e.1.1 (basisEl a2 a4 a6 p.1.2) * basisEl a2 a4 a6 p.1.1))
  map_add' c1 c2 := by ext e; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]
  map_smul' r c := by ext e; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, ← Finset.smul_sum, map_smul]
lemma exists_ne_zero_mem_ker_of_card_lt {α β : Type*} [Fintype α] [Fintype β] (f : (α → K) →ₗ[K] (β → K)) (hlt : Fintype.card β < Fintype.card α) : ∃ x : α → K, x ≠ 0 ∧ f x = 0 := by
  have hrk := LinearMap.finrank_range_add_finrank_ker f; have hle : Module.finrank K (LinearMap.range f) ≤ Module.finrank K (β → K) := Submodule.finrank_le _
  rw [Module.finrank_fintype_fun_eq_card K] at hrk hle
  have hpos : 0 < Module.finrank K (LinearMap.ker f) := by omega
  have hne : LinearMap.ker f ≠ ⊥ := fun h => by rw [h, finrank_bot] at hpos; omega
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hne with ⟨x, hx, hx0⟩; exact ⟨x, hx0, LinearMap.mem_ker.mp hx⟩
/-- **Headline Theorem (Section 3)**: Existence of nonzero auxiliary `Φ ∈ CubicRing K g` with
`wdeg Φ ≤ (R + 1) * q + R^2` and `eval (x0, y0) (Delta k Φ) = 0` for all `k < R`. -/
theorem exists_nonzero_aux_poly [Fintype K] [CharP K 3] {R : ℕ} (hR : 2 ≤ R) (hRq : R ^ 2 + R ≤ Fintype.card K - 2) : ∃ Φ : CR, Φ ≠ 0 ∧ wdeg Φ ≤ (R + 1) * Fintype.card K + R ^ 2 ∧
      ∀ (x0 y0 : K) (hy : y0 ^ 2 = (gC).eval x0), ∀ k < R, evalRingHom x0 y0 hy (Delta a2 a4 a6 k Φ) = 0 := by
  obtain ⟨d, _, hq_pow⟩ := FiniteField.card K 3; set q := Fintype.card K
  have hlt : Fintype.card (eqIdx q R) < Fintype.card (varIdx q R) := by simpa [Fintype.card_coe] using card_unknowns_gt_card_eqs hR hRq
  obtain ⟨c, hc_ne, hc_ker⟩ := exists_ne_zero_mem_ker_of_card_lt (stepanovMap a2 a4 a6 q R) hlt
  let term : varIdx q R → CR := fun p => c p • (basisEl a2 a4 a6 p.1.2 * (basisEl a2 a4 a6 p.1.1) ^ q); let Φ : CR := ∑ p : varIdx q R, term p
  have hmem_var : ∀ p : varIdx q R, p.1.1 ≤ R + 1 ∧ p.1.1 ≠ 1 ∧ p.1.2 ≤ amax q R p.1.1 ∧ p.1.2 ≠ 1 := by
    intro p; have hp := Finset.mem_sigma.mp p.2; exact ⟨(mem_orders_iff.mp hp.1).1, (mem_orders_iff.mp hp.1).2, (mem_orders_iff.mp hp.2).1, (mem_orders_iff.mp hp.2).2⟩
  have h_a_lt_q : ∀ p : varIdx q R, p.1.2 < q := fun p => by
    obtain ⟨hb, _, ha, _⟩ := hmem_var p; unfold amax at ha; split_ifs at ha <;> omega
  have hinj : ∀ p1 p2 : varIdx q R, p1.1.2 + q * p1.1.1 = p2.1.2 + q * p2.1.1 → p1 = p2 := fun p1 p2 heq => by
    have ha1 := h_a_lt_q p1; have ha2 := h_a_lt_q p2; have hq0 : 0 < q := by omega
    have hb_eq : p1.1.1 = p2.1.1 := by
      have h1 := congrArg (· / q) heq; rw [Nat.add_mul_div_left _ _ hq0, Nat.add_mul_div_left _ _ hq0, Nat.div_eq_of_lt ha1, Nat.div_eq_of_lt ha2, zero_add, zero_add] at h1; exact h1
    exact Subtype.ext (Sigma.ext hb_eq (heq_of_eq (by rw [hb_eq] at heq; omega)))
  have hterm_wdeg : ∀ p : varIdx q R, c p ≠ 0 → term p ≠ 0 ∧ wdeg (term p) = p.1.2 + q * p.1.1 := by
    intro p hcp; obtain ⟨_, hb1, _, ha1⟩ := hmem_var p; have ha := basisEl_ne_zero_and_wdeg a2 a4 a6 ha1; have hb := basisEl_ne_zero_and_wdeg a2 a4 a6 hb1
    have hbp := wdeg_pow_eq (cubicPoly_monic a2 a4 a6) (cubicPoly_natDegree a2 a4 a6) hb.1 q
    have hne := mul_ne_zero_of_monic_deg3 (cubicPoly_monic a2 a4 a6) (cubicPoly_natDegree a2 a4 a6) ha.1 hbp.1
    have hw := wdeg_mul_eq (cubicPoly_monic a2 a4 a6) (cubicPoly_natDegree a2 a4 a6) ha.1 hbp.1
    refine ⟨fun h0 => hne (by have := congrArg ((c p)⁻¹ • ·) h0; simpa [term, smul_smul, inv_mul_cancel₀ hcp] using this), by rw [wdeg_smul_eq hcp, hw, ha.2, hbp.2, hb.2]⟩
  have hS_ne : (Finset.univ.filter fun p : varIdx q R => c p ≠ 0).Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    exact hc_ne (funext fun p => by_contra fun hcp => Finset.notMem_empty p (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcp⟩))
  obtain ⟨pm, hpm_mem, hpm_max⟩ := Finset.exists_max_image _ (fun p : varIdx q R => p.1.2 + q * p.1.1) hS_ne; have hpm_info := hterm_wdeg pm (Finset.mem_filter.mp hpm_mem).2
  have hΦ_eq : Φ = term pm + ∑ p ∈ (Finset.univ.filter fun p : varIdx q R => c p ≠ 0).erase pm, term p := by
    have hsub : Φ = ∑ p ∈ Finset.univ.filter (fun p : varIdx q R => c p ≠ 0), term p := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p _ => by by_cases hcp : c p = 0 <;> simp [term, hcp]
    rw [hsub, ← Finset.add_sum_erase _ _ hpm_mem]
  have hrest_lt : (∑ p ∈ (Finset.univ.filter fun p : varIdx q R => c p ≠ 0).erase pm, term p) = 0 ∨
      wdeg (∑ p ∈ (Finset.univ.filter fun p : varIdx q R => c p ≠ 0).erase pm, term p) < wdeg (term pm) := by
    by_cases hE : ((Finset.univ.filter fun p : varIdx q R => c p ≠ 0).erase pm).Nonempty
    · right
      have hlt_each : ∀ p ∈ (Finset.univ.filter fun p : varIdx q R => c p ≠ 0).erase pm, wdeg (term p) < wdeg (term pm) := fun p hp => by
        have hp' := Finset.mem_erase.mp hp; rw [(hterm_wdeg p (Finset.mem_filter.mp hp'.2).2).2, hpm_info.2]; exact lt_of_le_of_ne (hpm_max p hp'.2) (fun heq => hp'.1 (hinj p pm heq))
      obtain ⟨p0, hp0⟩ := hE; have hpos : 0 < wdeg (term pm) := by have := hlt_each p0 hp0; omega
      have hle_sum := wdeg_sum_le _ term (wdeg (term pm) - 1) fun p hp => by have := hlt_each p hp; omega
      omega
    · left; rw [Finset.not_nonempty_iff_eq_empty.mp hE, Finset.sum_empty]
  have hΦ_ne_w := wdeg_add_eq_left_of_lt hpm_info.1 hrest_lt; rw [← hΦ_eq] at hΦ_ne_w
  have hΦ_wdeg : wdeg Φ ≤ (R + 1) * q + R ^ 2 := by
    rw [hΦ_ne_w.2, hpm_info.2]; obtain ⟨hb, _, ha, _⟩ := hmem_var pm; unfold amax at ha
    split_ifs at ha with htop
    · rw [htop]; ring_nf; omega
    · have hpm_le : pm.1.1 ≤ R := by omega
      have hqm : q * pm.1.1 ≤ R * q := by rw [mul_comm]; exact Nat.mul_le_mul_right q hpm_le
      have ha_q : pm.1.2 ≤ q := by omega
      nlinarith
  refine ⟨Φ, hΦ_ne_w.1, hΦ_wdeg, fun x0 y0 hy k hk => ?_⟩
  have hk_lt_q : k < 3 ^ (d : ℕ) := by rw [← hq_pow]; have : R ≤ R ^ 2 + R := Nat.le_add_left _ _; omega
  have hTk_zero : (∑ p : varIdx q R, c p • (Delta a2 a4 a6 k (basisEl a2 a4 a6 p.1.2) * basisEl a2 a4 a6 p.1.1)) = 0 := by
    apply eq_zero_of_wdeg_le_of_wcoeff_eq_zero a2 a4 a6 (D := q - 1 + k)
    · refine wdeg_sum_le _ _ _ fun p _ => le_trans (wdeg_smul_le _ _) ?_
      obtain ⟨hb, hb1, ha, ha1⟩ := hmem_var p
      have h1 := wdeg_mul_le (cubicPoly_monic a2 a4 a6) (cubicPoly_natDegree a2 a4 a6) (Delta a2 a4 a6 k (basisEl a2 a4 a6 p.1.2)) (basisEl a2 a4 a6 p.1.1)
      have h2 := wdeg_Delta_le a2 a4 a6 k (basisEl a2 a4 a6 p.1.2); rw [(basisEl_ne_zero_and_wdeg a2 a4 a6 ha1).2] at h2
      rw [(basisEl_ne_zero_and_wdeg a2 a4 a6 hb1).2] at h1; unfold amax at ha; split_ifs at ha with htop
      · have : p.1.2 + p.1.1 ≤ q - 1 := by omega
        omega
      · have : R + 1 ≤ R ^ 2 + R := by nlinarith
        have : p.1.1 ≤ q - 1 := by omega
        omega
    · intro m hm; exact congrFun hc_ker ⟨⟨k, m⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hk, hm⟩⟩
  have hDΦ : Delta a2 a4 a6 k Φ = ∑ p : varIdx q R, c p • (Delta a2 a4 a6 k (basisEl a2 a4 a6 p.1.2) * (basisEl a2 a4 a6 p.1.1) ^ q) := by
    simp only [Φ, term, map_sum, map_smul]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1; have hΔ := Delta_mul_frob a2 a4 a6 (d : ℕ) hk_lt_q (basisEl a2 a4 a6 p.1.2) (basisEl a2 a4 a6 p.1.1); rw [← hq_pow] at hΔ; exact hΔ
  have hev_smul : ∀ (r : K) (u : CR), evalRingHom x0 y0 hy (r • u) = r * evalRingHom x0 y0 hy u := fun r u => by
    simp [evalRingHom]; ring
  rw [hDΦ, map_sum]
  calc ∑ p : varIdx q R, evalRingHom x0 y0 hy (c p • (Delta a2 a4 a6 k (basisEl a2 a4 a6 p.1.2) * (basisEl a2 a4 a6 p.1.1) ^ q))
      = ∑ p : varIdx q R, c p * (evalRingHom x0 y0 hy (Delta a2 a4 a6 k (basisEl a2 a4 a6 p.1.2)) * (evalRingHom x0 y0 hy (basisEl a2 a4 a6 p.1.1)) ^ q) :=
        Finset.sum_congr rfl fun p _ => by rw [hev_smul, map_mul, map_pow]
    _ = ∑ p : varIdx q R, c p * (evalRingHom x0 y0 hy (Delta a2 a4 a6 k (basisEl a2 a4 a6 p.1.2)) * evalRingHom x0 y0 hy (basisEl a2 a4 a6 p.1.1)) :=
        Finset.sum_congr rfl fun p _ => by rw [FiniteField.pow_card]
    _ = evalRingHom x0 y0 hy (∑ p : varIdx q R, c p • (Delta a2 a4 a6 k (basisEl a2 a4 a6 p.1.2) * basisEl a2 a4 a6 p.1.1)) := by
        rw [map_sum]; exact Finset.sum_congr rfl fun p _ => by rw [hev_smul, map_mul]
    _ = 0 := by rw [hTk_zero, map_zero]
end AuxPolyConstruction
end StepanovAuxPoly

/-! ## Section 4: Norm Divisibility, Cubic Hasse Bound, Quadratic Twist & Quartic Mobius Bridge -/
section NormDivisibilityAndHasse
/-- Quadratic character `quadChar a ∈ {0, 1, -1}` over a field `K`. -/
def quadChar {K : Type*} [Field K] (a : K) : ℤ := if a = 0 then 0 else if IsSquare a then 1 else -1
/-- Character sum `S_P(f) = ∑_{x ∈ K} χ(f(x))` and affine point count `N_aff(g)`. -/
def S_P {K : Type*} [Field K] [Fintype K] (f : K[X]) : ℤ := ∑ x : K, quadChar (f.eval x)
def N_aff {K : Type*} [Field K] [Fintype K] (g : K[X]) : ℕ := (Finset.univ.filter fun p : K × K => p.2 ^ 2 = g.eval p.1).card
lemma two_ne_zero_of_char3 {K : Type*} [Field K] [CharP K 3] : (2 : K) ≠ 0 := fun h => by
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3; exact one_ne_zero (by linear_combination h3 - h : (1 : K) = 0)
lemma neg_one_ne_one_of_char3 {K : Type*} [Field K] [CharP K 3] : (-1 : K) ≠ 1 := fun h =>
  two_ne_zero_of_char3 (K := K) (by linear_combination -h)
lemma ringChar_ne_two_of_char3 {K : Type*} [Field K] [CharP K 3] : ringChar K ≠ 2 := by rw [ringChar.eq K 3]; norm_num
lemma quadChar_mul {K : Type*} [Field K] [Fintype K] [CharP K 3] (a b : K) : quadChar (a * b) = quadChar a * quadChar b := by
  by_cases ha : a = 0; · simp [quadChar, ha]
  by_cases hb : b = 0; · simp [quadChar, hb]
  have hab : a * b ≠ 0 := mul_ne_zero ha hb; obtain ⟨d, _, hq⟩ := FiniteField.card K 3
  have hodd : 2 * (Fintype.card K / 2) = Fintype.card K - 1 := by have h3odd : Odd (3 ^ (d : ℕ)) := Odd.pow (by decide); rw [hq]; rcases h3odd with ⟨k, hk⟩; omega
  have hpm : ∀ x : K, x ≠ 0 → x ^ (Fintype.card K / 2) = 1 ∨ x ^ (Fintype.card K / 2) = -1 := fun x hx =>
    sq_eq_one_iff.mp (by
      rw [← pow_mul, mul_comm, hodd]
      have h1 : x * x ^ (Fintype.card K - 1) = x * 1 := by rw [← pow_succ', Nat.sub_add_cancel (by rw [hq]; exact Nat.one_le_pow _ _ (by omega)), FiniteField.pow_card, mul_one]
      exact mul_left_cancel₀ hx h1)
  have hne : (-1 : K) ≠ 1 := neg_one_ne_one_of_char3; have hiff := fun {x : K} (hx : x ≠ 0) => FiniteField.isSquare_iff (ringChar_ne_two_of_char3 (K := K)) hx
  simp only [quadChar, ha, hb, hab, ↓reduceIte, hiff ha, hiff hb, hiff hab, mul_pow]; rcases hpm a ha with h1 | h1 <;> rcases hpm b hb with h2 | h2 <;> simp [h1, h2, hne]
lemma quadChar_sq_mul {K : Type*} [Field K] [Fintype K] [CharP K 3] {c : K} (hc : c ≠ 0) (a : K) : quadChar (c ^ 2 * a) = quadChar a := by
  have hsq : IsSquare (c ^ 2) := ⟨c, pow_two c⟩
  have hc1 : quadChar (c ^ 2) = 1 := by simp [quadChar, pow_ne_zero 2 hc, hsq]
  rw [quadChar_mul, hc1, one_mul]
lemma N_aff_eq_card_add_S_P {K : Type*} [Field K] [Fintype K] [CharP K 3] (g : K[X]) : (N_aff g : ℤ) = (Fintype.card K : ℤ) + S_P g := by
  have hcard : N_aff g = ∑ x : K, (Finset.univ.filter fun y : K => y ^ 2 = g.eval x).card := by
    unfold N_aff; rw [show (Finset.univ : Finset (K × K)) = Finset.univ ×ˢ Finset.univ from rfl, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun x _ => by rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hcard, Nat.cast_sum, S_P, show (Fintype.card K : ℤ) = ∑ _x : K, (1 : ℤ) by simp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h0 : g.eval x = 0
  · have hf : (Finset.univ.filter fun y : K => y ^ 2 = g.eval x) = {0} := by ext y; simp [h0]
    rw [hf, Finset.card_singleton]; simp [quadChar, h0]
  · by_cases hsq : IsSquare (g.eval x)
    · rcases hsq with ⟨y0, hy0⟩
      have hy0_ne : y0 ≠ 0 := fun h => h0 (by rw [hy0, h, mul_zero])
      have hne_neg : y0 ≠ -y0 := fun h =>
        two_ne_zero_of_char3 (K := K) (mul_right_cancel₀ hy0_ne (by linear_combination h))
      have hf : (Finset.univ.filter fun y : K => y ^ 2 = g.eval x) = {y0, -y0} := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, hy0, ← pow_two, sq_eq_sq_iff_eq_or_eq_neg]
      have hsq' : IsSquare (g.eval x) := ⟨y0, hy0⟩; rw [hf, Finset.card_pair hne_neg]; simp [quadChar, h0, hsq']
    · have hf : (Finset.univ.filter fun y : K => y ^ 2 = g.eval x) = ∅ := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact fun hy => hsq ⟨y, by rw [← hy, pow_two]⟩
      rw [hf, Finset.card_empty]; simp [quadChar, h0, hsq]
lemma deriv_eval_ne_zero_of_squarefree {K : Type*} [Field K] {g : K[X]} (hsf : Squarefree g) {x0 : K} (hx : g.eval x0 = 0) : g.derivative.eval x0 ≠ 0 := fun hd => by
  rcases dvd_iff_isRoot.mpr hx with ⟨q, hq⟩
  have hderiv : g.derivative = q + (Polynomial.X - Polynomial.C x0) * q.derivative := by rw [hq, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
  have hq0 : q.eval x0 = 0 := by have := congrArg (Polynomial.eval x0) hderiv; simp [hd] at this; exact this.symm
  rcases dvd_iff_isRoot.mpr hq0 with ⟨r, hr⟩
  have hdeg0 := natDegree_eq_zero_of_isUnit (hsf (Polynomial.X - Polynomial.C x0) ⟨r, by rw [hq, hr]; ring⟩)
  have hdeg1 := natDegree_X_sub_C x0; omega
lemma le_rootMultiplicity_of_aeval_series_vanish {K : Type*} [Field K] {P : K[X]} (hP : P ≠ 0) {x0 : K} {s : PowerSeries K} {r m : ℕ} (h0 : PowerSeries.coeff 0 s = x0)
    (hlow : ∀ j < r, PowerSeries.coeff j (s - PowerSeries.C x0) = 0)
    (hr : PowerSeries.coeff r (s - PowerSeries.C x0) ≠ 0)
    (hvan : ∀ k < m, PowerSeries.coeff k (Polynomial.aeval s P) = 0) :
    m ≤ r * rootMultiplicity x0 P := by
  set μ := rootMultiplicity x0 P; obtain ⟨Q, hPQ, hQdvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP x0
  have hQ0 : Q.eval x0 ≠ 0 := fun h => hQdvd (dvd_iff_isRoot.mpr h); let v : PowerSeries K := PowerSeries.mk fun n => PowerSeries.coeff (r + n) (s - PowerSeries.C x0)
  have hsv : s - PowerSeries.C x0 = PowerSeries.X ^ r * v := by
    apply PowerSeries.ext; intro n; by_cases hn : n < r
    · rw [hlow n hn, coeff_X_pow_mul_eq_zero hn]
    · conv_rhs => rw [show n = r + (n - r) by omega, coeff_X_pow_mul_add]
      simp [v, show r + (n - r) = n by omega]
  have hQ_c0 : ∀ Q0 : K[X], PowerSeries.coeff 0 (Polynomial.aeval s Q0) = Q0.eval x0 := fun Q0 => by
    induction Q0 using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 => simp [map_add, ih1, ih2]
    | monomial n c =>
      rw [aeval_monomial, eval_monomial, PowerSeries.algebraMap_eq, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
        ← PowerSeries.coeff_zero_eq_constantCoeff, h0]
  have haev : Polynomial.aeval s P = PowerSeries.X ^ (r * μ) * (v ^ μ * Polynomial.aeval s Q) := by
    rw [hPQ, map_mul, map_pow, map_sub, aeval_X, aeval_C, PowerSeries.algebraMap_eq, hsv, mul_pow, ← pow_mul, mul_assoc]
  have hne : PowerSeries.coeff (r * μ) (Polynomial.aeval s P) ≠ 0 := by
    have hshift := coeff_X_pow_mul_add (r * μ) 0 (v ^ μ * Polynomial.aeval s Q); rw [add_zero] at hshift
    rw [haev, hshift, coeff_mul_0, PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff, hQ_c0 Q]
    have hv0 : PowerSeries.coeff 0 v = PowerSeries.coeff r (s - PowerSeries.C x0) := by simp [v]
    rw [hv0]; exact mul_ne_zero (pow_ne_zero μ hr) hQ0
  by_contra hlt; exact hne (hvan (r * μ) (by omega))
section Divisibility
variable {K : Type*} [Field K] (a2 a4 a6 : K)
local notation "gC" => cubicPoly a2 a4 a6
local notation "CR" => CubicRing K (cubicPoly a2 a4 a6)
lemma coeff_normPoly_aeval_map_fgX_eq_zero {Φ : CR} {R : ℕ} {x0 y0 : K} (hy : y0 ^ 2 = (gC).eval x0)
    (hvan : ∀ y1 : K, ∀ hy1 : y1 ^ 2 = (gC).eval x0, ∀ k < R, evalRingHom x0 y1 hy1 (Delta a2 a4 a6 k Φ) = 0) :
    ∀ k < 2 * R, PowerSeries.coeff k (Polynomial.aeval (PowerSeries.map (evalRingHom x0 y0 hy) (fgX a2 a4 a6)) (normPoly Φ)) = 0 := by
  let ev := evalRingHom x0 y0 hy
  have hy' : (-y0) ^ 2 = (gC).eval x0 := by rw [neg_sq]; exact hy
  let ev' := evalRingHom x0 (-y0) hy'
  have hmap_aeval : ∀ p : K[X], PowerSeries.map ev (Polynomial.aeval (fgX a2 a4 a6) p) = Polynomial.aeval (PowerSeries.map ev (fgX a2 a4 a6)) p := fun p => by
    induction p using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 => simp [map_add, ih1, ih2]
    | monomial n c =>
      simp only [aeval_monomial, algebraMap_K_ps, map_mul, map_pow, PowerSeries.map_C, PowerSeries.algebraMap_eq]; congr 2; simp [ev, evalRingHom]
  have hmap_conj : PowerSeries.map ev (conjNegZ a2 a4 a6 (tau a2 a4 a6 Φ)) = negZ (PowerSeries.map ev' (tau a2 a4 a6 Φ)) := by
    apply PowerSeries.ext; intro n; simp only [PowerSeries.coeff_map, coeff_conjNegZ, coeff_negZ, map_mul, map_pow, map_neg, map_one]
    congr 1; exact (evalRingHom_neg_eq_comp_conj x0 y0 hy hy' _).symm
  intro k hk; rw [← hmap_aeval, ← tau_mul_conjNegZ_tau, map_mul, hmap_conj, PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hsum := Finset.mem_antidiagonal.mp hp
  by_cases h1 : p.1 < R
  · rw [PowerSeries.coeff_map, show PowerSeries.coeff p.1 (tau a2 a4 a6 Φ) = Delta a2 a4 a6 p.1 Φ from rfl, hvan y0 hy p.1 h1, zero_mul]
  · rw [coeff_negZ, PowerSeries.coeff_map ev']
    rw [show PowerSeries.coeff p.2 (tau a2 a4 a6 Φ) = Delta a2 a4 a6 p.2 Φ from rfl, hvan (-y0) hy' p.2 (by omega), mul_zero, mul_zero]
/-- **Headline Theorem (Section 4)**: At `y0 ≠ 0`, `(X - C x0)^(2*R) ∣ normPoly Φ`. -/
theorem dvd_normPoly_of_y_ne_zero [CharP K 3] {Φ : CR} (hΦ : Φ ≠ 0) {R : ℕ} {x0 y0 : K} (hy : y0 ^ 2 = (gC).eval x0) (hy0 : y0 ≠ 0)
    (hvan : ∀ y1 : K, ∀ hy1 : y1 ^ 2 = (gC).eval x0, ∀ k < R, evalRingHom x0 y1 hy1 (Delta a2 a4 a6 k Φ) = 0) :
    (Polynomial.X - Polynomial.C x0) ^ (2 * R) ∣ normPoly Φ := by
  have hNne := (natDegree_normPoly_eq_wdeg (cubicPoly_monic a2 a4 a6) (cubicPoly_natDegree a2 a4 a6) hΦ).1; set s := PowerSeries.map (evalRingHom x0 y0 hy) (fgX a2 a4 a6)
  have h0 : PowerSeries.coeff 0 s = x0 := by simp [s, PowerSeries.coeff_map, coeff_fgX_0, evalRingHom]
  have h1 : PowerSeries.coeff 1 (s - PowerSeries.C x0) ≠ 0 := by
    simp only [map_sub, PowerSeries.coeff_C, Nat.one_ne_zero, ↓reduceIte, sub_zero, s, PowerSeries.coeff_map, coeff_fgX_1, evalRingHom_apply, smul_A, smul_B,
      varY_A, varY_B, mul_zero, mul_one, eval_zero, eval_C, zero_add]
    exact mul_ne_zero two_ne_zero_of_char3 hy0
  have hlow : ∀ j < 1, PowerSeries.coeff j (s - PowerSeries.C x0) = 0 := by
    intro j hj
    have hj0 : j = 0 := by omega
    rw [hj0, map_sub, h0, PowerSeries.coeff_C]; simp
  have hmult := le_rootMultiplicity_of_aeval_series_vanish hNne (r := 1) (m := 2 * R) h0 hlow h1 (coeff_normPoly_aeval_map_fgX_eq_zero a2 a4 a6 hy hvan); rw [one_mul] at hmult
  exact dvd_trans (pow_dvd_pow _ hmult) (pow_rootMultiplicity_dvd (normPoly Φ) x0)
/-- **Headline Theorem (Section 4)**: At `g(x0) = 0` (`g` squarefree), `(X - C x0)^R ∣ normPoly Φ`. -/
theorem dvd_normPoly_of_y_eq_zero {Φ : CR} (hΦ : Φ ≠ 0) {R : ℕ} (hsf : Squarefree gC) {x0 : K} (hx0 : (gC).eval x0 = 0)
    (hvan : ∀ y1 : K, ∀ hy1 : y1 ^ 2 = (gC).eval x0, ∀ k < R, evalRingHom x0 y1 hy1 (Delta a2 a4 a6 k Φ) = 0) :
    (Polynomial.X - Polynomial.C x0) ^ R ∣ normPoly Φ := by
  have hy : (0 : K) ^ 2 = (gC).eval x0 := by rw [hx0]; simp
  have hNne := (natDegree_normPoly_eq_wdeg (cubicPoly_monic a2 a4 a6) (cubicPoly_natDegree a2 a4 a6) hΦ).1; set s := PowerSeries.map (evalRingHom x0 0 hy) (fgX a2 a4 a6)
  have h0 : PowerSeries.coeff 0 s = x0 := by simp [s, PowerSeries.coeff_map, coeff_fgX_0, evalRingHom]
  have h1 : PowerSeries.coeff 1 (s - PowerSeries.C x0) = 0 := by simp [s, PowerSeries.coeff_map, coeff_fgX_1, evalRingHom]
  have h2 : PowerSeries.coeff 2 (s - PowerSeries.C x0) ≠ 0 := by
    simp only [map_sub, PowerSeries.coeff_C, OfNat.ofNat_ne_zero, ↓reduceIte, sub_zero, s, PowerSeries.coeff_map, coeff_fgX_2, evalRingHom_apply, ofPoly_A, ofPoly_B,
      eval_zero, zero_mul, add_zero]
    exact deriv_eval_ne_zero_of_squarefree hsf hx0
  have hlow : ∀ j < 2, PowerSeries.coeff j (s - PowerSeries.C x0) = 0 := by
    intro j hj; interval_cases j
    · rw [map_sub, h0, PowerSeries.coeff_C]; simp
    · exact h1
  have hmult := le_rootMultiplicity_of_aeval_series_vanish hNne (r := 2) (m := 2 * R) h0 hlow h2 (coeff_normPoly_aeval_map_fgX_eq_zero a2 a4 a6 hy hvan)
  exact dvd_trans (pow_dvd_pow _ (by omega : R ≤ rootMultiplicity x0 (normPoly Φ))) (pow_rootMultiplicity_dvd (normPoly Φ) x0)
end Divisibility
lemma prod_linear_pow_dvd {K : Type*} [Field K] (s : Finset K) (m : K → ℕ) {P : K[X]} (hdvd : ∀ x ∈ s, (Polynomial.X - Polynomial.C x) ^ m x ∣ P) :
    (∏ x ∈ s, (Polynomial.X - Polynomial.C x) ^ m x) ∣ P := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop : IsCoprime ((Polynomial.X - Polynomial.C a) ^ m a) (∏ x ∈ s, (Polynomial.X - Polynomial.C x) ^ m x) := by
      refine IsCoprime.prod_right fun x hx => ?_
      have hne : x - a ≠ 0 := sub_ne_zero.mpr (fun h => ha (h ▸ hx))
      have hlin : IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X - Polynomial.C x) := ⟨Polynomial.C (x - a)⁻¹, -Polynomial.C (x - a)⁻¹, by
          have : Polynomial.C (x - a)⁻¹ * (Polynomial.X - Polynomial.C a) + -Polynomial.C (x - a)⁻¹ * (Polynomial.X - Polynomial.C x) =
              Polynomial.C ((x - a)⁻¹ * (x - a)) := by simp [map_mul, map_sub]; ring
          rw [this, inv_mul_cancel₀ hne, map_one]⟩
      exact (hlin.pow_left).pow_right
    exact hcop.mul_dvd (hdvd a (Finset.mem_insert_self a s)) (ih fun x hx => hdvd x (Finset.mem_insert_of_mem hx))
/-- **Headline Theorem (Section 4)**: One-sided Stepanov cubic point count & character sum bound. -/
theorem stepanov_cubic_upper {K : Type*} [Field K] [Fintype K] [CharP K 3] {g : K[X]} (hm : g.Monic) (hd : g.natDegree = 3) (hsf : Squarefree g)
    {R : ℕ} (hR : 2 ≤ R) (hRq : R ^ 2 + R ≤ Fintype.card K - 2) :
    R * N_aff g ≤ (R + 1) * Fintype.card K + R ^ 2 ∧ S_P g ≤ (R + Fintype.card K / R : ℕ) := by
  set q := Fintype.card K; rw [eq_cubicPoly_of_monic_deg3 hm hd] at hsf ⊢
  set a2 := g.coeff 2; set a4 := g.coeff 1; set a6 := g.coeff 0; obtain ⟨Φ, hΦ_ne, hΦ_wdeg, hΦ_van⟩ := exists_nonzero_aux_poly (K := K) a2 a4 a6 hR hRq
  let mult : K → ℕ := fun x =>
    if (cubicPoly a2 a4 a6).eval x = 0 then R else if IsSquare ((cubicPoly a2 a4 a6).eval x) then 2 * R else 0
  have hdvd : (∏ x : K, (Polynomial.X - Polynomial.C x) ^ mult x) ∣ normPoly Φ := by
    refine prod_linear_pow_dvd Finset.univ mult fun x _ => ?_
    dsimp only [mult]; split_ifs with h0 hsq
    · exact dvd_normPoly_of_y_eq_zero a2 a4 a6 hΦ_ne hsf h0 (fun y1 hy1 k hk => hΦ_van x y1 hy1 k hk)
    · rcases hsq with ⟨y0, hy0⟩
      exact dvd_normPoly_of_y_ne_zero a2 a4 a6 hΦ_ne (by rw [pow_two, hy0]) (fun h => h0 (by rw [hy0, h, mul_zero])) (fun y1 hy1 k hk => hΦ_van x y1 hy1 k hk)
    · simp
  have hN := natDegree_normPoly_eq_wdeg (cubicPoly_monic a2 a4 a6) (cubicPoly_natDegree a2 a4 a6) hΦ_ne; have hdeg_le := natDegree_le_of_dvd hdvd hN.1
  have hdeg_prod : (∏ x : K, (Polynomial.X - Polynomial.C x) ^ mult x).natDegree = ∑ x : K, mult x := by
    rw [natDegree_prod _ _ fun x _ => pow_ne_zero _ (X_sub_C_ne_zero x)]
    exact Finset.sum_congr rfl fun x _ => by rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have hsum_mult : ∑ x : K, mult x = R * N_aff (cubicPoly a2 a4 a6) := by
    have hna := N_aff_eq_card_add_S_P (cubicPoly a2 a4 a6)
    have hz : ((∑ x : K, mult x : ℕ) : ℤ) = (R : ℤ) * ((q : ℤ) + S_P (cubicPoly a2 a4 a6)) := by
      rw [Nat.cast_sum, S_P, show (q : ℤ) = ∑ _x : K, (1 : ℤ) by simp [q], ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by dsimp only [mult, quadChar]; split_ifs <;> push_cast <;> ring
    rw [← hna] at hz; exact_mod_cast hz
  have hRN : R * N_aff (cubicPoly a2 a4 a6) ≤ (R + 1) * q + R ^ 2 := by rw [← hsum_mult, ← hdeg_prod]; exact le_trans hdeg_le (hN.2 ▸ hΦ_wdeg)
  refine ⟨hRN, ?_⟩
  have hna := N_aff_eq_card_add_S_P (cubicPoly a2 a4 a6)
  have hdiv : (q : ℤ) = (R : ℤ) * (q / R : ℕ) + (q % R : ℕ) := by exact_mod_cast (Nat.div_add_mod q R).symm
  have hmod_z : ((q % R : ℕ) : ℤ) < R := by exact_mod_cast Nat.mod_lt q (by omega)
  have hR_z : (2 : ℤ) ≤ R := by exact_mod_cast hR
  have hRN_z : (R : ℤ) * ((q : ℤ) + S_P (cubicPoly a2 a4 a6)) ≤ ((R + 1) * q + R ^ 2 : ℕ) := by rw [← hna]; exact_mod_cast hRN
  by_contra hgt
  have hge : (R : ℤ) + (q / R : ℕ) + 1 ≤ S_P (cubicPoly a2 a4 a6) := by
    have : ¬ S_P (cubicPoly a2 a4 a6) ≤ (R : ℤ) + (q / R : ℕ) := by simpa [Nat.cast_add] using hgt
    omega
  push_cast at hRN_z; nlinarith
lemma exists_nonsquare_char3 {K : Type*} [Field K] [Fintype K] [CharP K 3] : ∃ ν : K, ν ≠ 0 ∧ ¬ IsSquare ν := by
  obtain ⟨d, _, hq⟩ := FiniteField.card K 3; set q := Fintype.card K
  have hq3 : 3 ≤ q := by rw [hq]; exact Nat.le_self_pow (Nat.pos_of_ne_zero (PNat.ne_zero d)).ne' 3
  let P : K[X] := Polynomial.X ^ (q / 2) - 1
  have hP_ne : P ≠ 0 := fun h0 => by
    have := congrArg (fun p : K[X] => p.coeff (q / 2)) h0
    rw [coeff_zero, show P.coeff (q / 2) = 1 from by
      simp [P, coeff_X_pow, coeff_one, show q / 2 ≠ 0 by omega]] at this
    exact one_ne_zero this
  have hP_deg : P.natDegree ≤ q / 2 := le_trans (natDegree_sub_le _ _) (max_le (by rw [natDegree_X_pow]) (by simp))
  have hlt : P.roots.toFinset.card < (Finset.univ.erase (0 : K)).card := by
    have h1 := Multiset.toFinset_card_le P.roots; have h2 := card_roots' P; rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
  obtain ⟨ν, hν_mem, hν_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt; have hν0 : ν ≠ 0 := (Finset.mem_erase.mp hν_mem).1
  refine ⟨ν, hν0, ?_⟩
  rw [FiniteField.isSquare_iff (ringChar_ne_two_of_char3 (K := K)) hν0]; intro hpow; apply hν_not
  rw [Multiset.mem_toFinset, mem_roots hP_ne, IsRoot.def]; simp only [P, eval_sub, eval_pow, eval_X, eval_one]; exact sub_eq_zero.mpr hpow
def polyScaleEquiv {K : Type*} [Field K] {c : K} (hc : c ≠ 0) : K[X] ≃+* K[X] where
  toFun p := Polynomial.aeval (Polynomial.C c * Polynomial.X) p
  invFun p := Polynomial.aeval (Polynomial.C c⁻¹ * Polynomial.X) p
  left_inv p := by
    induction p using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 => simp [map_add, ih1, ih2]
    | monomial n a =>
      simp only [aeval_monomial, algebraMap_eq, map_mul, map_pow, aeval_C, aeval_X]; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul, C_mul_X_pow_eq_monomial]
  right_inv p := by
    induction p using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 => simp [map_add, ih1, ih2]
    | monomial n a =>
      simp only [aeval_monomial, algebraMap_eq, map_mul, map_pow, aeval_C, aeval_X]; rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul, C_mul_X_pow_eq_monomial]
  map_mul' p q := map_mul _ p q
  map_add' p q := map_add _ p q
/-- **Headline Theorem (Section 4)**: Two-sided Stepanov cubic bound via quadratic twist. -/
theorem stepanov_cubic_abs {K : Type*} [Field K] [Fintype K] [CharP K 3] {g : K[X]} (hm : g.Monic) (hd : g.natDegree = 3) (hsf : Squarefree g)
    {R : ℕ} (hR : 2 ≤ R) (hRq : R ^ 2 + R ≤ Fintype.card K - 2) :
    |S_P g| ≤ (R + Fintype.card K / R : ℕ) := by
  have hup := (stepanov_cubic_upper hm hd hsf hR hRq).2; obtain ⟨ν, hν0, hν_nsq⟩ := exists_nonsquare_char3 (K := K)
  have hg_eq := eq_cubicPoly_of_monic_deg3 hm hd; let gtw : K[X] := cubicPoly (g.coeff 2 * ν) (g.coeff 1 * ν ^ 2) (g.coeff 0 * ν ^ 3)
  have htw_eval : ∀ x : K, gtw.eval (ν * x) = ν ^ 3 * g.eval x := fun x => by
    conv_rhs => rw [hg_eq]
    dsimp only [gtw]; simp [cubicPoly]; ring
  have htw_sf : Squarefree gtw := by
    let φ := polyScaleEquiv (inv_ne_zero hν0)
    have hgtw : gtw = Polynomial.C (ν ^ 3) * φ g := by
      conv_rhs => rw [hg_eq]
      dsimp only [gtw, φ, polyScaleEquiv, RingEquiv.coe_mk, Equiv.coe_fn_mk]; simp only [cubicPoly, map_add, map_mul, map_pow, aeval_X, aeval_C, algebraMap_eq]
      have hCinv : Polynomial.C ν * Polynomial.C ν⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hν0, map_one]
      linear_combination -(Polynomial.X ^ 3 * (Polynomial.C ν ^ 2 * Polynomial.C ν⁻¹ ^ 2 + Polynomial.C ν * Polynomial.C ν⁻¹ + 1) +
          Polynomial.C (g.coeff 2) * Polynomial.X ^ 2 * (Polynomial.C ν ^ 2 * Polynomial.C ν⁻¹ + Polynomial.C ν) +
          Polynomial.C (g.coeff 1) * Polynomial.X * Polynomial.C ν ^ 2) * hCinv
    intro p ⟨q, hq⟩
    have hp' : φ.symm p * φ.symm p ∣ g := by
      have h1 := congrArg φ.symm hq
      have hC : φ.symm (Polynomial.C (ν ^ 3)) = Polynomial.C (ν ^ 3) := by simp [φ, polyScaleEquiv]
      rw [hgtw, map_mul, hC, RingEquiv.symm_apply_apply, map_mul, map_mul] at h1
      refine ⟨Polynomial.C (ν ^ 3)⁻¹ * φ.symm q, ?_⟩
      have h2 := congrArg (Polynomial.C (ν ^ 3)⁻¹ * ·) h1; rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (pow_ne_zero 3 hν0), map_one, one_mul] at h2; rw [h2]; ring
    have hu := (hsf (φ.symm p) hp').map φ.toMonoidHom; simpa using hu
  have hS_tw : S_P gtw = -S_P g := by
    unfold S_P; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun x _ => ν⁻¹ * x) (fun _ _ => Finset.mem_univ _) (fun x1 _ x2 _ h => mul_left_cancel₀ (inv_ne_zero hν0) h)
      (fun x _ => ⟨ν * x, Finset.mem_univ _, by simp [hν0]⟩) (fun x _ => ?_)
    have h1 : gtw.eval x = ν ^ 3 * g.eval (ν⁻¹ * x) := by simpa [mul_inv_cancel_left₀ hν0] using htw_eval (ν⁻¹ * x)
    rw [h1, show ν ^ 3 * g.eval (ν⁻¹ * x) = ν ^ 2 * (ν * g.eval (ν⁻¹ * x)) by ring, quadChar_sq_mul hν0, quadChar_mul]; simp only [quadChar, hν0, hν_nsq, ↓reduceIte]; split_ifs <;> ring
  have hlo := (stepanov_cubic_upper (cubicPoly_monic _ _ _) (cubicPoly_natDegree _ _ _) htw_sf hR hRq).2; rw [hS_tw] at hlo; exact abs_le.mpr ⟨by omega, hup⟩
/-- **Headline Theorem (Section 4)**: Unconditional Hasse cubic bound for ALL `q = 3^d` (`d ≥ 1`)
and exact 0-gap Hasse bound `|S_P g| ≤ 2 * s` for ALL even `d ≥ 2` (`q = s^2`). -/
theorem hasse_cubic_bound_general_and_even {K : Type*} [Field K] [Fintype K] [CharP K 3] {g : K[X]} (hm : g.Monic) (hd : g.natDegree = 3) (hsf : Squarefree g) :
    |S_P g| ≤ (Nat.sqrt (4 * Fintype.card K) + 1 : ℕ) ∧
    (∀ s : ℕ, Fintype.card K = s ^ 2 → |S_P g| ≤ (2 * s : ℕ)) := by
  obtain ⟨d, _, hq⟩ := FiniteField.card K 3; set q := Fintype.card K
  have hgen : |S_P g| ≤ (Nat.sqrt (4 * q) + 1 : ℕ) := by
    by_cases hd1 : (d : ℕ) = 1
    · have hq3 : q = 3 := by rw [hq, hd1]; norm_num
      have htriv : |S_P g| ≤ (q : ℤ) := by
        unfold S_P
        exact le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (Finset.sum_le_sum (g := fun _ => (1 : ℤ)) fun x _ => by unfold quadChar; split_ifs <;> norm_num) (by simp [q]))
      have hrt12 : 3 ≤ Nat.sqrt 12 := Nat.le_sqrt.mpr (by norm_num)
      rw [hq3] at htriv ⊢; rw [show 4 * 3 = 12 by norm_num]; omega
    · have hd2 : 2 ≤ (d : ℕ) := by have := d.pos; omega
      have hq9 : 9 ≤ q := by rw [hq]; exact le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) hd2)
      by_cases hq9_eq : q = 9
      · have hstep : |S_P g| ≤ (2 + q / 2 : ℕ) := stepanov_cubic_abs hm hd hsf (R := 2) (by omega) (by omega)
        have hrt36 : 6 ≤ Nat.sqrt 36 := Nat.le_sqrt.mpr (by norm_num)
        rw [hq9_eq] at hstep ⊢; rw [show 4 * 9 = 36 by norm_num]; norm_num at hstep; omega
      · have hq27 : 27 ≤ q := by
          have hd3 : 3 ≤ (d : ℕ) := by
            by_contra hlt; exact hq9_eq (by rw [hq, show (d : ℕ) = 2 by omega]; norm_num)
          rw [hq]; exact le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) hd3)
        set s0 := Nat.sqrt (4 * q - 7); set R := (s0 - 1) / 2; have hs0_ge : 10 ≤ s0 := Nat.le_sqrt.mpr (by omega)
        have hR3 : 3 ≤ R := by omega
        have hs0_sq : s0 ^ 2 ≤ 4 * q - 7 := Nat.sqrt_le' _; have hs0_lt : 4 * q - 7 < (s0 + 1) ^ 2 := Nat.lt_succ_sqrt' _
        have hRq : R ^ 2 + R ≤ q - 2 := by
          have h1 : 2 * R + 1 ≤ s0 := by omega
          have h2 : (2 * R + 1) ^ 2 ≤ 4 * q - 7 := le_trans (Nat.pow_le_pow_left h1 2) hs0_sq
          have h3 : 4 * (R ^ 2 + R) + 1 ≤ 4 * q - 7 := by linarith
          omega
        have hq_ub : q ≤ R ^ 2 + 3 * R + 3 := by
          have h1 : s0 + 1 ≤ 2 * R + 3 := by omega
          have h2 : 4 * q - 7 < (2 * R + 3) ^ 2 := lt_of_lt_of_le hs0_lt (Nat.pow_le_pow_left h1 2)
          have h3 : (2 * R + 3) ^ 2 = 4 * R ^ 2 + 12 * R + 9 := by ring
          omega
        have hstep : |S_P g| ≤ (R + q / R : ℕ) := stepanov_cubic_abs hm hd hsf (by omega : 2 ≤ R) hRq
        have hm_le : R + q / R ≤ Nat.sqrt (4 * q) + 1 := by
          set m := R + q / R
          have hRm : R * m ≤ R ^ 2 + q := by have := Nat.mul_div_le q R; dsimp only [m]; nlinarith
          have hm1 : R * (m - 1) ≤ R ^ 2 + q - R := by rw [Nat.mul_sub_left_distrib, mul_one]; exact Nat.sub_le_sub_right hRm R
          have h1 : (R ^ 2 + q - R) ^ 2 ≤ 4 * q * R ^ 2 := by
            zify [show R ≤ R ^ 2 + q by nlinarith]
            have : (q : ℤ) ≤ (R : ℤ) ^ 2 + 3 * R + 3 := by exact_mod_cast hq_ub
            have : (R : ℤ) ^ 2 + R + 2 ≤ q := by zify [show 2 ≤ q by omega] at hRq; linarith
            have : (3 : ℤ) ≤ R := by omega
            nlinarith [sq_nonneg ((q : ℤ) - R ^ 2 - R)]
          have hsq' : (m - 1) ^ 2 ≤ 4 * q := by
            have hmul : (m - 1) ^ 2 * R ^ 2 ≤ 4 * q * R ^ 2 :=
              le_trans (by rw [show (m - 1) ^ 2 * R ^ 2 = (R * (m - 1)) ^ 2 by ring]; exact Nat.pow_le_pow_left hm1 2) h1
            exact Nat.le_of_mul_le_mul_right hmul (by nlinarith)
          have := Nat.le_sqrt'.mpr hsq'; omega
        exact le_trans hstep (by exact_mod_cast hm_le)
  refine ⟨hgen, fun s hs => ?_⟩
  have hs3 : 3 ≤ s := by
    by_contra hlt; interval_cases s
    · rw [hs] at hq; norm_num at hq; exact absurd hq.symm (by positivity)
    · have : 3 ≤ 3 ^ (d : ℕ) := Nat.le_self_pow (Nat.pos_of_ne_zero (PNat.ne_zero d)).ne' 3; omega
    · have h4 : 3 ^ (d : ℕ) = 4 := by rw [← hq, hs]; norm_num
      have h3d : 3 ∣ 3 ^ (d : ℕ) := dvd_pow_self 3 (Nat.pos_of_ne_zero (PNat.ne_zero d)).ne'; rw [h4] at h3d; norm_num at h3d
  have hRq : (s - 1) ^ 2 + (s - 1) ≤ q - 2 := by rw [hs]; zify [show 1 ≤ s by omega, show 2 ≤ s ^ 2 by nlinarith]; nlinarith
  have hstep := stepanov_cubic_abs hm hd hsf (R := s - 1) (by omega) hRq
  have hdiv : q / (s - 1) = s + 1 := by
    rw [hs, show s ^ 2 = (s - 1) * (s + 1) + 1 by zify [show 1 ≤ s by omega]; ring, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  rw [hdiv, show s - 1 + (s + 1) = 2 * s by omega] at hstep; exact hstep
lemma sq_le_sq_of_abs_le {x y : ℤ} (h : |x| ≤ y) : x ^ 2 ≤ y ^ 2 := by have habs := abs_le.mp h; nlinarith
lemma quartic_mobius_S_P_eq {K : Type*} [Field K] [Fintype K] [CharP K 3] (b1 b2 b3 b4 : K) (h14 : b1 ≠ b4) (h24 : b2 ≠ b4) (h34 : b3 ≠ b4) :
    S_P ((Polynomial.X + Polynomial.C b1) * (Polynomial.X + Polynomial.C b2) * (Polynomial.X + Polynomial.C b3) * (Polynomial.X + Polynomial.C b4)) + 1 =
    S_P ((Polynomial.X + Polynomial.C ((b2 - b4) * (b3 - b4))) * (Polynomial.X + Polynomial.C ((b1 - b4) * (b3 - b4))) * (Polynomial.X + Polynomial.C ((b1 - b4) * (b2 - b4)))) := by
  set d1 := b1 - b4; set d2 := b2 - b4; set d3 := b3 - b4; have hd1 : d1 ≠ 0 := sub_ne_zero.mpr h14; have hd2 : d2 ≠ 0 := sub_ne_zero.mpr h24
  have hd3 : d3 ≠ 0 := sub_ne_zero.mpr h34; have hc3 : d1 * d2 * d3 ≠ 0 := mul_ne_zero (mul_ne_zero hd1 hd2) hd3
  let f : K[X] := (Polynomial.X + Polynomial.C b1) * (Polynomial.X + Polynomial.C b2) * (Polynomial.X + Polynomial.C b3) * (Polynomial.X + Polynomial.C b4)
  let g : K[X] := (Polynomial.X + Polynomial.C (d2 * d3)) * (Polynomial.X + Polynomial.C (d1 * d3)) * (Polynomial.X + Polynomial.C (d1 * d2))
  let h : K[X] := (1 + Polynomial.C d1 * Polynomial.X) * (1 + Polynomial.C d2 * Polynomial.X) * (1 + Polynomial.C d3 * Polynomial.X)
  have hSg_h : S_P g = S_P h := by
    unfold S_P
    refine Finset.sum_bij (fun x _ => (d1 * d2 * d3)⁻¹ * x) (fun _ _ => Finset.mem_univ _) (fun x1 _ x2 _ heq => mul_left_cancel₀ (inv_ne_zero hc3) heq)
      (fun t _ => ⟨(d1 * d2 * d3) * t, Finset.mem_univ _, by rw [← mul_assoc, inv_mul_cancel₀ hc3, one_mul]⟩) (fun x _ => ?_)
    have hev : g.eval x = (d1 * d2 * d3) ^ 2 * h.eval ((d1 * d2 * d3)⁻¹ * x) := by
      simp only [g, h, eval_mul, eval_add, eval_X, eval_C, eval_one]
      have h1 : d1 * (d2 * d3) * ((d1 * d2 * d3)⁻¹ * x) = x := by rw [show d1 * (d2 * d3) = d1 * d2 * d3 by ring, ← mul_assoc, mul_inv_cancel₀ hc3, one_mul]
      calc (x + d2 * d3) * (x + d1 * d3) * (x + d1 * d2) = (d2 * d3 * (1 + d1 * ((d1 * d2 * d3)⁻¹ * x))) * (d1 * d3 * (1 + d2 * ((d1 * d2 * d3)⁻¹ * x))) *
              (d1 * d2 * (1 + d3 * ((d1 * d2 * d3)⁻¹ * x))) := by
            congr 1; · congr 1 <;> linear_combination -h1
            · linear_combination -h1
        _ = _ := by ring
    rw [hev, quadChar_sq_mul hc3]
  change S_P f + 1 = S_P g; rw [hSg_h]; unfold S_P; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (-b4)), ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
  have hf0 : quadChar (f.eval (-b4)) = 0 := by simp [f, quadChar]
  have hh0 : quadChar (h.eval 0) = 1 := by simp [h, quadChar]
  rw [hf0, zero_add, hh0, add_comm]; congr 1
  refine Finset.sum_bij (fun x _ => (x + b4)⁻¹) ?_ ?_ ?_ ?_
  · intro x hx; rw [Finset.mem_erase] at hx ⊢
    exact ⟨inv_ne_zero (fun h0 => hx.1 (eq_neg_of_add_eq_zero_left h0)), Finset.mem_univ _⟩
  · intro x1 _ x2 _ heq; linear_combination inv_injective heq
  · intro t ht; have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
    exact ⟨-b4 + t⁻¹, Finset.mem_erase.mpr ⟨fun heq => inv_ne_zero ht0 (by linear_combination heq), Finset.mem_univ _⟩, by simp⟩
  · intro x hx
    have hx0 : x + b4 ≠ 0 := fun h0 => (Finset.mem_erase.mp hx).1 (eq_neg_of_add_eq_zero_left h0); have hinv : (x + b4) * (x + b4)⁻¹ = 1 := mul_inv_cancel₀ hx0
    have hev : f.eval x = ((x + b4) ^ 2) ^ 2 * h.eval (x + b4)⁻¹ := by
      simp only [f, h, d1, d2, d3, eval_mul, eval_add, eval_X, eval_C, eval_one]
      have ha : x + b1 = (x + b4) * (1 + (b1 - b4) * (x + b4)⁻¹) := by linear_combination -(b1 - b4) * hinv
      have hb : x + b2 = (x + b4) * (1 + (b2 - b4) * (x + b4)⁻¹) := by linear_combination -(b2 - b4) * hinv
      have hc : x + b3 = (x + b4) * (1 + (b3 - b4) * (x + b4)⁻¹) := by linear_combination -(b3 - b4) * hinv
      rw [ha, hb, hc]; ring
    rw [hev, quadChar_sq_mul (pow_ne_zero 2 hx0)]
/-- **Headline Theorem (Section 4)**: Elementary 3-line Mobius bridge from any split squarefree
quartic `f(X) = ∏_{j=1}^4 (X + b_j)` to a monic squarefree cubic `g`, yielding unconditional
Hasse bounds for all `d ≥ 1`, exact 0-gap Hasse for even `d`, and `9 * (S_P f)^2 ≤ 64 * q`. -/
theorem hasse_quartic_mobius_bridge {K : Type*} [Field K] [Fintype K] [CharP K 3] (b1 b2 b3 b4 : K) (h12 : b1 ≠ b2) (h13 : b1 ≠ b3) (h14 : b1 ≠ b4)
    (h23 : b2 ≠ b3) (h24 : b2 ≠ b4) (h34 : b3 ≠ b4) :
    let f : K[X] := (Polynomial.X + Polynomial.C b1) * (Polynomial.X + Polynomial.C b2) * (Polynomial.X + Polynomial.C b3) * (Polynomial.X + Polynomial.C b4)
    let d1 := b1 - b4; let d2 := b2 - b4; let d3 := b3 - b4
    let g : K[X] := (Polynomial.X + Polynomial.C (d2 * d3)) * (Polynomial.X + Polynomial.C (d1 * d3)) * (Polynomial.X + Polynomial.C (d1 * d2))
    S_P f + 1 = S_P g ∧ |S_P f + 1| ≤ (Nat.sqrt (4 * Fintype.card K) + 1 : ℕ) ∧
    (∀ s : ℕ, Fintype.card K = s ^ 2 → |S_P f + 1| ≤ (2 * s : ℕ)) ∧
    |S_P f| ≤ (Nat.sqrt (4 * Fintype.card K) + 2 : ℕ) ∧
    9 * (S_P f) ^ 2 ≤ 64 * (Fintype.card K : ℤ) := by
  intro f d1 d2 d3 g; have hd1 : d1 ≠ 0 := sub_ne_zero.mpr h14; have hd2 : d2 ≠ 0 := sub_ne_zero.mpr h24
  have hd3 : d3 ≠ 0 := sub_ne_zero.mpr h34; have hm : g.Monic := ((monic_X_add_C _).mul (monic_X_add_C _)).mul (monic_X_add_C _)
  have hdeg : g.natDegree = 3 := by
    have h1 := X_add_C_ne_zero (d2 * d3); have h2 := X_add_C_ne_zero (d1 * d3); have h3 := X_add_C_ne_zero (d1 * d2)
    simp only [g, natDegree_mul (mul_ne_zero h1 h2) h3, natDegree_mul h1 h2, natDegree_X_add_C]
  have hsf : Squarefree g := by
    have hcop : ∀ {u v : K}, u ≠ v → IsCoprime (Polynomial.X + Polynomial.C u) (Polynomial.X + Polynomial.C v) := fun {u v} huv => ⟨Polynomial.C (u - v)⁻¹, -Polynomial.C (u - v)⁻¹, by
        have : Polynomial.C (u - v)⁻¹ * (Polynomial.X + Polynomial.C u) + -Polynomial.C (u - v)⁻¹ * (Polynomial.X + Polynomial.C v) =
            Polynomial.C ((u - v)⁻¹ * (u - v)) := by simp [map_mul, map_sub]; ring
        rw [this, inv_mul_cancel₀ (sub_ne_zero.mpr huv), map_one]⟩
    have he12 : d2 * d3 ≠ d1 * d3 := fun h => h12 (by have := mul_right_cancel₀ hd3 h; dsimp [d1, d2] at this; linear_combination -this)
    have he13 : d2 * d3 ≠ d1 * d2 := fun h => h13 (by have := mul_left_cancel₀ hd2 (by linear_combination h : d2 * d3 = d2 * d1); dsimp [d1, d3] at this; linear_combination -this)
    have he23 : d1 * d3 ≠ d1 * d2 := fun h => h23 (by have := mul_left_cancel₀ hd1 h; dsimp [d2, d3] at this; linear_combination -this)
    have hsf_lin : ∀ u : K, Squarefree (Polynomial.X + Polynomial.C u) := fun u p ⟨q, hq⟩ => by
      have hp0 : p ≠ 0 := fun h => X_add_C_ne_zero u (by rw [hq, h]; simp); have hq0 : q ≠ 0 := fun h => X_add_C_ne_zero u (by rw [hq, h]; simp)
      have hdeg1 := congrArg Polynomial.natDegree hq; rw [natDegree_X_add_C, natDegree_mul (mul_ne_zero hp0 hp0) hq0, natDegree_mul hp0 hp0] at hdeg1
      have hp_deg0 : p.natDegree = 0 := by omega
      rw [eq_C_of_natDegree_eq_zero hp_deg0]; exact isUnit_C.mpr (Ne.isUnit fun hc => hp0 (by rw [eq_C_of_natDegree_eq_zero hp_deg0, hc, map_zero]))
    exact squarefree_mul_iff.mpr ⟨((hcop he13).mul_left (hcop he23)).isRelPrime, squarefree_mul_iff.mpr ⟨(hcop he12).isRelPrime, hsf_lin _, hsf_lin _⟩, hsf_lin _⟩
  have hmob : S_P f + 1 = S_P g := quartic_mobius_S_P_eq b1 b2 b3 b4 h14 h24 h34; obtain ⟨hgen, heven⟩ := hasse_cubic_bound_general_and_even hm hdeg hsf
  have hcard4 : 4 ≤ Fintype.card K := by
    have hsub : ({b1, b2, b3, b4} : Finset K).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [h12, h13, h14, h23, h24, h34]
    exact hsub ▸ Finset.card_le_univ _
  have hq9 : 9 ≤ Fintype.card K := by
    obtain ⟨d, _, hq⟩ := FiniteField.card K 3
    have hd2 : 2 ≤ (d : ℕ) := by
      by_contra hlt; have : (d : ℕ) = 1 := by have := d.pos; omega
      rw [this] at hq; omega
    rw [hq]; exact le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) hd2)
  have hgen_f : |S_P f + 1| ≤ (Nat.sqrt (4 * Fintype.card K) + 1 : ℕ) := by rw [hmob]; exact hgen
  have heven_f : ∀ s : ℕ, Fintype.card K = s ^ 2 → |S_P f + 1| ≤ (2 * s : ℕ) := fun s hs => by
    rw [hmob]; exact heven s hs
  have hSf_le : |S_P f| ≤ (Nat.sqrt (4 * Fintype.card K) + 2 : ℕ) := by
    have htri : |S_P f| ≤ |S_P f + 1| + 1 := by simpa using abs_sub (S_P f + 1) 1
    push_cast at hgen_f ⊢; linarith
  have hw4 : 9 * (S_P f) ^ 2 ≤ 64 * (Fintype.card K : ℤ) := by
    set a := Nat.sqrt (4 * Fintype.card K); have ha6 : 6 ≤ a := Nat.le_sqrt.mpr (by omega); have ha_sq : a ^ 2 ≤ 4 * Fintype.card K := Nat.sqrt_le' _
    have hnat : 9 * (a + 2) ^ 2 ≤ 64 * Fintype.card K := by
      have h1 : 36 * a ≤ 6 * a ^ 2 := by rw [pow_two]; nlinarith
      have h2 : 36 ≤ a ^ 2 := by rw [pow_two]; nlinarith
      have h3 : 9 * (a + 2) ^ 2 = 9 * a ^ 2 + 36 * a + 36 := by ring
      omega
    have hsq_le : (S_P f) ^ 2 ≤ ((a + 2 : ℕ) : ℤ) ^ 2 := sq_le_sq_of_abs_le hSf_le
    have hnat_z : 9 * ((a + 2 : ℕ) : ℤ) ^ 2 ≤ 64 * (Fintype.card K : ℤ) := by exact_mod_cast hnat
    exact le_trans (mul_le_mul_of_nonneg_left hsq_le (by norm_num)) hnat_z
  exact ⟨hmob, hgen_f, heven_f, hSf_le, hw4⟩
end NormDivisibilityAndHasse
end
end Char3Chowla.StepanovHasse
