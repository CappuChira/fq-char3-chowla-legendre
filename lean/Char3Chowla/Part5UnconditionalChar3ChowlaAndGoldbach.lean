import Char3Chowla.Part1F3PolyAndTrinityCRT
import Char3Chowla.Part2StepanovHasse
import Char3Chowla.Part3AllMod3AndLagrangeBurgess
import Char3Chowla.Part4UniversalBezoutStepanovWeil
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Finite.GaloisField
/-!
# Repo D Sprint 5: Unconditional Char-3 Chowla & Goldbach Assembly (`Part5`)
End-to-end zero-axiom Lean 4.36 assembly linking `Part1`–`Part4` across Bridges `B1`–`B4`:
1. **Bridge `B1`:** `jacobiF3_eq_quadChar_adjoinRoot` (`Part1.jacobiF3` ↔ `Part2`/`Part4.quadChar`).
2. **Bridge `B2`:** Galois-orbit composite `2r`-th moment `composite_W2r_bound` (`F_3` & `F_9`).
3. **Bridge `B3`:** Ultrametric zero-boundary shift + `Part3.sum_nuCount_sq_le_twice` + 3-factor
   Hölder + prime-polynomial lower bound -> `burgess_unconditional_F3` (`Part3.burgessSaving`).
4. **Bridge `B4`:** Unconditional Theorems `5.1`–`5.4` (`3^{-n/144 + εn}` all `n mod 3`, cube-ball Goldbach `L > 7n/8`, skewed `k`-pt `k = 1..6`, and `F_9[T]` zero-sign `9^{-n/144 + εn}`).
-/
open scoped BigOperators Polynomial Classical
open Polynomial UniqueFactorizationMonoid
namespace Char3Chowla.Unconditional
noncomputable section
/-! ## Section 1: Bridge `B1` (`jacobiF3` ↔ `quadChar` on `AdjoinRoot P` & Generic `quadPolyChar`) -/
section BridgeB1
/-- Definitional agreement between `Part2.StepanovHasse.quadChar` and `Part4.UniversalWeil.quadChar`. -/
theorem quadChar_eq_rfl {K : Type*} [Field K] : @StepanovHasse.quadChar K _ = @UniversalWeil.quadChar K _ := rfl
/-- Definitional agreement between `Part2.StepanovHasse.S_P` and `Part4.UniversalWeil.S_P`. -/
theorem S_P_eq_rfl {K : Type*} [Field K] [Fintype K] : @StepanovHasse.S_P K _ _ = @UniversalWeil.S_P K _ _ := rfl
lemma two_ne_zero_adjoinRoot {Fq : Type*} [Field Fq] (h2 : (2 : Fq) ≠ 0) {P : Fq[X]} [Fact (Irreducible P)] : (2 : AdjoinRoot P) ≠ 0 := by intro h; have hmap : algebraMap Fq (AdjoinRoot P) 2 = 0 := (by rw [map_ofNat]; exact h); exact h2 ((algebraMap Fq (AdjoinRoot P)).injective (hmap.trans (map_zero _).symm))
lemma card_adjoinRoot_eq {Fq : Type*} [Field Fq] [Fintype Fq] {P : Fq[X]} [hPi : Fact (Irreducible P)] : Nat.card (AdjoinRoot P) = (Fintype.card Fq) ^ P.natDegree := by let pb := AdjoinRoot.powerBasis hPi.out.ne_zero; have : Module.Finite Fq (AdjoinRoot P) := pb.finite; rw [Module.natCard_eq_pow_finrank (K := Fq), Nat.card_eq_fintype_card, pb.finrank, AdjoinRoot.powerBasis_dim hPi.out.ne_zero]
/-- **Bridge `B1` Headline Theorem**: `Part1.jacobiF3 A P = UniversalWeil.quadChar (AdjoinRoot.mk P A)`. -/
theorem jacobiF3_eq_quadChar_adjoinRoot {P : F3Poly} (hPm : P.Monic) (hPi : Irreducible P) (A : F3Poly) : let _ : Fact (Irreducible P) := ⟨hPi⟩
    jacobiF3 A P = UniversalWeil.quadChar (AdjoinRoot.mk P A) := by
  have : Fact (Irreducible P) := ⟨hPi⟩; let pb := AdjoinRoot.powerBasis hPm.ne_zero; have : Module.Finite (ZMod 3) (AdjoinRoot P) := pb.finite; have : Finite (AdjoinRoot P) := Module.finite_of_finite (ZMod 3); let _ : Fintype (AdjoinRoot P) := Fintype.ofFinite (AdjoinRoot P); have h2 : (2 : AdjoinRoot P) ≠ 0 := two_ne_zero_adjoinRoot (by decide : (2 : ZMod 3) ≠ 0); have hcard : Fintype.card (AdjoinRoot P) = 3 ^ P.natDegree := (by rw [← Nat.card_eq_fintype_card, card_adjoinRoot_eq, ZMod.card])
  have hdiv : Fintype.card (AdjoinRoot P) / 2 = (3 ^ P.natDegree - 1) / 2 := (by rw [hcard]; rcases Odd.pow (by decide : Odd 3) (n := P.natDegree) with ⟨k, hk⟩; omega)
  have heuler : (AdjoinRoot.mk P A) ^ ((3 ^ P.natDegree - 1) / 2) = algebraMap (ZMod 3) (AdjoinRoot P) (resF3 A P) := (by have hmk := congrArg (AdjoinRoot.mk P) (pow_euler_mod_eq_C_resF3 hPm hPi A); rw [AdjoinRoot.mk_C] at hmk; have hrem : AdjoinRoot.mk P (A ^ ((3 ^ P.natDegree - 1) / 2) % P) = (AdjoinRoot.mk P A) ^ ((3 ^ P.natDegree - 1) / 2) := (by rw [← map_pow]; exact AdjoinRoot.mk_eq_mk.mpr ⟨-(A ^ ((3 ^ P.natDegree - 1) / 2) / P), by linear_combination EuclideanDomain.div_add_mod (A ^ ((3 ^ P.natDegree - 1) / 2)) P⟩); exact hrem.symm.trans hmk)
  by_cases ha0 : AdjoinRoot.mk P A = 0; · have hdvd : P ∣ A := AdjoinRoot.mk_eq_zero.mp ha0; have hnc : ¬ IsCoprime A P := fun hc => hPi.not_isUnit (hc.isUnit_of_dvd' hdvd dvd_rfl); have hj0 : jacobiF3 A P = 0 := (by by_contra hne; exact hnc ((jacobiF3_ne_zero_iff_isCoprime hPm.ne_zero).mp hne)); rw [hj0, ha0]; unfold UniversalWeil.quadChar; simp
  · have hndvd : ¬ (P ∣ A) := fun hd => ha0 (AdjoinRoot.mk_eq_zero.mpr hd)
    have hcop : IsCoprime A P := isCoprime_of_no_common_irreducible fun p hp hpA hpP => hndvd (dvd_trans (hp.associated_of_dvd hPi hpP).symm.dvd hpA); have hres_ne : resF3 A P ≠ 0 := (resF3_ne_zero_iff_isCoprime hPm.ne_zero).mpr hcop; have hsq_iff := FiniteField.isSquare_iff (UniversalWeil.ringChar_ne_two h2) ha0; rw [hdiv, heuler] at hsq_iff; rw [jacobiF3_eq_zmod3ToInt_resF3]; unfold UniversalWeil.quadChar zmod3ToInt; simp only [ha0, hres_ne, ↓reduceIte]; rcases zmod3_cases (resF3 A P) with h0 | h1 | h2'; · exact absurd h0 hres_ne
    · rw [h1, map_one] at hsq_iff; simp [h1, hsq_iff]
    · have hne1 : algebraMap (ZMod 3) (AdjoinRoot P) (2 : ZMod 3) ≠ (1 : AdjoinRoot P) := fun heq =>
        (by decide : (2 : ZMod 3) ≠ 1) ((algebraMap (ZMod 3) (AdjoinRoot P)).injective (by rwa [map_one]))
      have hnsq : ¬ IsSquare (AdjoinRoot.mk P A) := (by rw [hsq_iff, h2']; exact hne1); simp only [h2', hnsq, show (2 : ZMod 3) ≠ 1 by decide, ↓reduceIte]
/-- Generic odd-characteristic polynomial quadratic character over any field `Fq`. -/
def quadPolyChar {Fq : Type*} [Field Fq] [DecidableEq Fq] (A M : Fq[X]) : ℤ := if M = 0 then 0 else ((normalizedFactors M).map fun P => if hPi : Irreducible P then let _ : Fact (Irreducible P) := ⟨hPi⟩; UniversalWeil.quadChar (AdjoinRoot.mk P A) else 0).prod
lemma monic_eq_of_associated_gen {Fq : Type*} [Field Fq] {P Q : Fq[X]} (hP : P.Monic) (hQ : Q.Monic) (h : Associated P Q) : P = Q := by rcases h with ⟨u, hu⟩; obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp u.isUnit; have hlc := congrArg Polynomial.leadingCoeff hu; rw [leadingCoeff_mul, hP.leadingCoeff, one_mul, hQ.leadingCoeff, ← hc, leadingCoeff_C] at hlc; simpa [← hc, hlc] using hu
lemma monic_of_mem_normalizedFactors_gen {Fq : Type*} [Field Fq] [DecidableEq Fq] {M P : Fq[X]} (hP : P ∈ normalizedFactors M) : P.Monic := by rw [← normalize_normalized_factor P hP]; exact Polynomial.monic_normalize (irreducible_of_normalized_factor P hP).ne_zero
lemma prod_normalizedFactors_eq_of_monic_gen {Fq : Type*} [Field Fq] [DecidableEq Fq] {M : Fq[X]} (hMm : M.Monic) : (normalizedFactors M).prod = M := by
  have haux : ∀ s : Multiset Fq[X], (∀ P ∈ s, P.Monic) → s.prod.Monic := fun s hs => (by induction s using Multiset.induction_on with | empty => exact monic_one | cons a t ih => rw [Multiset.prod_cons]; exact (hs a (Multiset.mem_cons_self a t)).mul (ih fun P hP => hs P (Multiset.mem_cons_of_mem hP)))
  exact monic_eq_of_associated_gen (haux _ fun _ hP => monic_of_mem_normalizedFactors_gen hP) hMm (prod_normalizedFactors hMm.ne_zero)
lemma nodup_normalizedFactors_of_squarefree_gen {Fq : Type*} [Field Fq] [DecidableEq Fq] {M : Fq[X]} (hM0 : M ≠ 0) (hMsf : Squarefree M) : (normalizedFactors M).Nodup := by
  rw [Multiset.nodup_iff_count_le_one]; intro P; by_contra hgt; have h2 : 2 ≤ (normalizedFactors M).count P := (by omega); have hP := irreducible_of_normalized_factor P (Multiset.count_pos.mp (Nat.lt_of_lt_of_le (by norm_num) h2))
  have hle : Multiset.replicate 2 P ≤ normalizedFactors M := Multiset.le_iff_count.mpr fun Q => by
    rw [Multiset.count_replicate]; split_ifs with hq; · subst hq; exact h2
    · exact Nat.zero_le _
  have hP2 : P * P ∣ M := (by have := dvd_trans (Multiset.prod_dvd_prod_of_le hle) (prod_normalizedFactors hM0).dvd; rwa [Multiset.prod_replicate, sq] at this); exact hP.not_isUnit (hMsf P hP2)
/-- Over `F_3[T]`, `jacobiF3 A M` agrees identically with `quadPolyChar A M` for every monic `M`. -/
theorem jacobiF3_eq_quadPolyChar {M : F3Poly} (hMm : M.Monic) (A : F3Poly) : jacobiF3 A M = quadPolyChar A M := by rw [unfactored_legendrification_factors hMm A]; unfold quadPolyChar; simp only [hMm.ne_zero, ↓reduceIte]; congr 1; refine Multiset.map_congr rfl fun P hP => ?_; have hPi : Irreducible P := irreducible_of_normalized_factor P hP; simp only [hPi, ↓reduceDIte]; exact jacobiF3_eq_quadChar_adjoinRoot (monic_of_mem_normalizedFactors hP) hPi A
lemma quadPolyChar_irred {Fq : Type*} [Field Fq] [DecidableEq Fq] {P : Fq[X]} (hPm : P.Monic) (hPi : Irreducible P) (A : Fq[X]) : let _ : Fact (Irreducible P) := ⟨hPi⟩
    quadPolyChar A P = UniversalWeil.quadChar (AdjoinRoot.mk P A) := by
  have : Fact (Irreducible P) := ⟨hPi⟩; unfold quadPolyChar; simp only [hPm.ne_zero, ↓reduceIte]; have hnorm : normalize P = P := monic_eq_of_associated_gen (Polynomial.monic_normalize hPi.ne_zero) hPm (normalize_associated P); rw [normalizedFactors_irreducible hPi, hnorm]; simp [hPi]
lemma quadPolyChar_one_right {Fq : Type*} [Field Fq] [DecidableEq Fq] (A : Fq[X]) : quadPolyChar A (1 : Fq[X]) = 1 := by unfold quadPolyChar; simp
lemma quadPolyChar_mul_right {Fq : Type*} [Field Fq] [DecidableEq Fq] {A M1 M2 : Fq[X]} (h1 : M1 ≠ 0) (h2 : M2 ≠ 0) : quadPolyChar A (M1 * M2) = quadPolyChar A M1 * quadPolyChar A M2 := by unfold quadPolyChar; simp only [mul_ne_zero h1 h2, h1, h2, ↓reduceIte]; rw [normalizedFactors_mul h1 h2, Multiset.map_add, Multiset.prod_add]
lemma quadPolyChar_mul_left {Fq : Type*} [Field Fq] [DecidableEq Fq] [Fintype Fq] (h2 : (2 : Fq) ≠ 0) (A1 A2 M : Fq[X]) : quadPolyChar (A1 * A2) M = quadPolyChar A1 M * quadPolyChar A2 M := by
  by_cases hM : M = 0; · subst hM; simp [quadPolyChar]
  unfold quadPolyChar; simp only [hM, ↓reduceIte]
  have haux : ∀ s : Multiset Fq[X], (∀ P ∈ s, Irreducible P) → (s.map fun P => if hPi : Irreducible P then let _ : Fact (Irreducible P) := ⟨hPi⟩; UniversalWeil.quadChar (AdjoinRoot.mk P (A1 * A2)) else 0).prod = (s.map fun P => if hPi : Irreducible P then let _ : Fact (Irreducible P) := ⟨hPi⟩; UniversalWeil.quadChar (AdjoinRoot.mk P A1) else 0).prod * (s.map fun P => if hPi : Irreducible P then let _ : Fact (Irreducible P) := ⟨hPi⟩; UniversalWeil.quadChar (AdjoinRoot.mk P A2) else 0).prod := fun s hs => by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons P t ih =>
      have hPi : Irreducible P := hs P (Multiset.mem_cons_self P t); have : Fact (Irreducible P) := ⟨hPi⟩; have : Module.Finite Fq (AdjoinRoot P) := (AdjoinRoot.powerBasis hPi.ne_zero).finite; have : Finite (AdjoinRoot P) := Module.finite_of_finite Fq; let _ : Fintype (AdjoinRoot P) := Fintype.ofFinite (AdjoinRoot P); rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, ih fun Q hQ => hs Q (Multiset.mem_cons_of_mem hQ)]
      simp only [hPi, ↓reduceDIte, map_mul, UniversalWeil.quadChar_mul (two_ne_zero_adjoinRoot h2)]; ring
  exact haux _ fun P hP => irreducible_of_normalized_factor P hP
lemma quadPolyChar_congr {Fq : Type*} [Field Fq] [DecidableEq Fq] {A1 A2 M : Fq[X]} (h : M ∣ A1 - A2) : quadPolyChar A1 M = quadPolyChar A2 M := by
  by_cases hM : M = 0; · subst hM; simp [quadPolyChar]
  unfold quadPolyChar; simp only [hM, ↓reduceIte]; congr 1; refine Multiset.map_congr rfl fun P hP => ?_; have hPi : Irreducible P := irreducible_of_normalized_factor P hP; simp only [hPi, ↓reduceDIte]; have hmk : AdjoinRoot.mk P A1 = AdjoinRoot.mk P A2 := sub_eq_zero.mp (by rw [← map_sub]; exact AdjoinRoot.mk_eq_zero.mpr (dvd_trans (dvd_of_mem_normalizedFactors hP) h)); rw [hmk]
lemma quadPolyChar_abs_le_one {Fq : Type*} [Field Fq] [DecidableEq Fq] (A M : Fq[X]) : |quadPolyChar A M| ≤ 1 := by
  by_cases hM : M = 0; · subst hM; simp [quadPolyChar]
  unfold quadPolyChar; simp only [hM, ↓reduceIte]; have haux : ∀ s : Multiset ℤ, (∀ x ∈ s, |x| ≤ 1) → |s.prod| ≤ 1 := fun s hs => (by induction s using Multiset.induction_on with | empty => simp | cons a t ih => rw [Multiset.prod_cons, abs_mul]; have ha := hs a (Multiset.mem_cons_self a t); have ht := ih fun x hx => hs x (Multiset.mem_cons_of_mem hx); nlinarith [abs_nonneg a, abs_nonneg t.prod])
  refine haux _ fun x hx => ?_; rcases Multiset.mem_map.mp hx with ⟨P, _, rfl⟩; split_ifs with hPi; · have : Fact (Irreducible P) := ⟨hPi⟩; unfold UniversalWeil.quadChar; split_ifs <;> norm_num
  · norm_num
lemma quadPolyChar_sq_of_isCoprime {Fq : Type*} [Field Fq] [DecidableEq Fq] {A M : Fq[X]} (hcop : IsCoprime A M) (hM : M ≠ 0) : (quadPolyChar A M) ^ 2 = 1 := by
  unfold quadPolyChar; simp only [hM, ↓reduceIte]
  have haux : ∀ s : Multiset Fq[X], (∀ P ∈ s, Irreducible P ∧ ¬ (P ∣ A)) → ((s.map fun P => if hPi : Irreducible P then let _ : Fact (Irreducible P) := ⟨hPi⟩; UniversalWeil.quadChar (AdjoinRoot.mk P A) else 0).prod) ^ 2 = 1 := fun s hs => by
    induction s using Multiset.induction_on with | empty => simp | cons P t ih => have hP := hs P (Multiset.mem_cons_self P t); rw [Multiset.map_cons, Multiset.prod_cons, mul_pow, ih fun Q hQ => hs Q (Multiset.mem_cons_of_mem hQ), mul_one]; simp only [hP.1, ↓reduceDIte]; have : Fact (Irreducible P) := ⟨hP.1⟩; have hne : AdjoinRoot.mk P A ≠ 0 := fun hz => hP.2 (AdjoinRoot.mk_eq_zero.mp hz); unfold UniversalWeil.quadChar; simp only [hne, ↓reduceIte]; split_ifs <;> norm_num
  refine haux _ fun P hP => ⟨irreducible_of_normalized_factor P hP, fun hPA => (irreducible_of_normalized_factor P hP).not_isUnit (hcop.isUnit_of_dvd' hPA (dvd_of_mem_normalizedFactors hP))⟩
lemma quadPolyChar_cube {Fq : Type*} [Field Fq] [DecidableEq Fq] [Fintype Fq] (h2 : (2 : Fq) ≠ 0) (A M : Fq[X]) : quadPolyChar (A ^ 3) M = quadPolyChar A M := by rw [pow_succ, pow_two, quadPolyChar_mul_left h2, quadPolyChar_mul_left h2]; have hle := abs_le.mp (quadPolyChar_abs_le_one A M); have hval : quadPolyChar A M = 0 ∨ quadPolyChar A M = 1 ∨ quadPolyChar A M = -1 := (by omega); rcases hval with h | h | h <;> rw [h] <;> norm_num
lemma quadPolyChar_prod_factors_squarefree {Fq : Type*} [Field Fq] [DecidableEq Fq] {M : Fq[X]} (hMm : M.Monic) (hMsf : Squarefree M) (A : Fq[X]) : quadPolyChar A M = ∏ P ∈ (normalizedFactors M).toFinset, if hPi : Irreducible P then let _ : Fact (Irreducible P) := ⟨hPi⟩; UniversalWeil.quadChar (AdjoinRoot.mk P A)
      else 0 := by
  unfold quadPolyChar; simp only [hMm.ne_zero, ↓reduceIte]; change _ = (((normalizedFactors M).toFinset.val).map _).prod; rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (nodup_normalizedFactors_of_squarefree_gen hMm.ne_zero hMsf)]
end BridgeB1
/-! ## Section 2: Bridge `B2` (Galois-Orbit Composite Moment `W_{2r}(M, B)`) -/
section BridgeB2
/-- Fixed-point-free involutions on `Fin (2 * r)` (cardinality `≤ (2r - 1)!!`). -/
def fpfInvolutions (r : ℕ) : Finset (Equiv.Perm (Fin (2 * r))) := Finset.univ.filter fun τ => (∀ j, τ (τ j) = j) ∧ (∀ j, τ j ≠ j)
lemma card_fpfInvolutions_le (r : ℕ) : (fpfInvolutions r).card ≤ AllMod3Lagrange.doubleFactorialOdd r := by
  induction r with
  | zero => exact le_trans (Finset.card_le_univ _) (by simp [AllMod3Lagrange.doubleFactorialOdd])
  | succ r ih =>
    unfold AllMod3Lagrange.doubleFactorialOdd; let zero0 : Fin (2 * (r + 1)) := ⟨0, by omega⟩; let fiber : Fin (2 * r + 1) → Finset (Equiv.Perm (Fin (2 * (r + 1)))) := fun c => (fpfInvolutions (r + 1)).filter fun τ => τ zero0 = zero0.succAbove c; have hcov : fpfInvolutions (r + 1) ⊆ Finset.univ.biUnion fiber := fun τ hτ => (by obtain ⟨c, hc⟩ := Fin.exists_succAbove_eq ((Finset.mem_filter.mp hτ).2.2 zero0); exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, Finset.mem_filter.mpr ⟨hτ, hc.symm⟩⟩)
    have hfib_le : ∀ c : Fin (2 * r + 1), (fiber c).card ≤ (fpfInvolutions r).card := fun c => by
      let emb : Fin (2 * r) → Fin (2 * (r + 1)) := fun i => zero0.succAbove (c.succAbove i); have hemb_inj : Function.Injective emb := Fin.succAbove_right_injective.comp Fin.succAbove_right_injective; have hemb_ne0 : ∀ i, emb i ≠ zero0 := fun i => Fin.succAbove_ne zero0 _; have hemb_nec : ∀ i, emb i ≠ zero0.succAbove c := fun i h => Fin.succAbove_ne c i (Fin.succAbove_right_injective h)
      have hemb_surj : ∀ y : Fin (2 * (r + 1)), y ≠ zero0 → y ≠ zero0.succAbove c → ∃ i, emb i = y := fun y hy0 hyc => (by obtain ⟨y1, rfl⟩ := Fin.exists_succAbove_eq hy0; obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (fun h : y1 = c => hyc (congrArg zero0.succAbove h)); exact ⟨i, rfl⟩)
      let restrict : fiber c → fpfInvolutions r := fun ⟨τ, hτ⟩ => by
        have hmem := Finset.mem_filter.mp hτ; have hinv := (Finset.mem_filter.mp hmem.1).2.1; have hfp := (Finset.mem_filter.mp hmem.1).2.2; have h0c : τ zero0 = zero0.succAbove c := hmem.2; have hc0 : τ (zero0.succAbove c) = zero0 := (by rw [← h0c, hinv]); let f : Fin (2 * r) → Fin (2 * r) := fun i => Classical.choose (hemb_surj (τ (emb i)) (fun h => hemb_nec i (τ.injective (h.trans hc0.symm))) (fun h => hemb_ne0 i (τ.injective (h.trans h0c.symm))))
        have hf_eq : ∀ i, emb (f i) = τ (emb i) := fun i => Classical.choose_spec (hemb_surj (τ (emb i)) (fun h => hemb_nec i (τ.injective (h.trans hc0.symm))) (fun h => hemb_ne0 i (τ.injective (h.trans h0c.symm)))); have hf_inv : Function.LeftInverse f f := fun i => hemb_inj (by rw [hf_eq, hf_eq, hinv]); exact ⟨⟨f, f, hf_inv, hf_inv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_inv, fun j hj => (by have hj' : f j = j := hj; exact hfp (emb j) (by rw [← hf_eq j, hj']))⟩⟩
      have hres_inj : Function.Injective restrict := fun ⟨τ1, hτ1⟩ ⟨τ2, hτ2⟩ heq => by
        have h1 := Finset.mem_filter.mp hτ1; have h2 := Finset.mem_filter.mp hτ2; have h1i := (Finset.mem_filter.mp h1.1).2.1; have h2i := (Finset.mem_filter.mp h2.1).2.1; apply Subtype.ext; ext x; by_cases hx0 : x = zero0; · rw [hx0, h1.2, h2.2]
        by_cases hxc : x = zero0.succAbove c; · rw [hxc, ← h1.2, h1i, h1.2, ← h2.2, h2i]
        obtain ⟨i, rfl⟩ := hemb_surj x hx0 hxc; have he1 : emb ((restrict ⟨τ1, hτ1⟩).1 i) = τ1 (emb i) := Classical.choose_spec (hemb_surj (τ1 (emb i)) (fun h => hemb_nec i (τ1.injective (h.trans (by rw [← h1.2, h1i])))) (fun h => hemb_ne0 i (τ1.injective (h.trans h1.2.symm)))); have he2 : emb ((restrict ⟨τ2, hτ2⟩).1 i) = τ2 (emb i) := Classical.choose_spec (hemb_surj (τ2 (emb i)) (fun h => hemb_nec i (τ2.injective (h.trans (by rw [← h2.2, h2i])))) (fun h => hemb_ne0 i (τ2.injective (h.trans h2.2.symm)))); rw [← he1, ← he2, heq]
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective restrict hres_inj
    calc (fpfInvolutions (r + 1)).card ≤ ∑ c : Fin (2 * r + 1), (fiber c).card := le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
      _ ≤ ∑ _c : Fin (2 * r + 1), (fpfInvolutions r).card := Finset.sum_le_sum fun c _ => hfib_le c
      _ = (2 * r + 1) * (fpfInvolutions r).card := by simp
      _ ≤ (2 * r + 1) * AllMod3Lagrange.doubleFactorialOdd r := Nat.mul_le_mul_left _ ih
lemma exists_fpfInv_on_finset {α : Type*} [DecidableEq α] (s : Finset α) (hs : Even s.card) : ∃ f : α → α, (∀ x ∈ s, f x ∈ s ∧ f (f x) = x ∧ f x ≠ x) ∧ (∀ x ∉ s, f x = x) := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases h0 : n = 0; · subst h0; have hs0 : s = ∅ := Finset.card_eq_zero.mp hn; subst hs0; exact ⟨id, by simp, fun _ _ => rfl⟩
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < s.card); have hcard1 : (s.erase x).card = n - 1 := (by rw [Finset.card_erase_of_mem hx, hn]); obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rcases hs with ⟨k, hk⟩; omega : 0 < (s.erase x).card); have hyx : y ≠ x := (Finset.mem_erase.mp hy).1; have hys : y ∈ s := (Finset.mem_erase.mp hy).2; let s' := (s.erase x).erase y; have hcard2 : s'.card = n - 2 := (by rw [Finset.card_erase_of_mem hy, hcard1]; omega); obtain ⟨f', hf'in, hf'out⟩ := ih (n - 2) (by omega) s' (by rcases hs with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩) hcard2
    refine ⟨fun z => if z = x then y else if z = y then x else f' z, fun z hz => ?_, fun z hz => ?_⟩
    · by_cases hzx : z = x; · subst hzx; simp [hys, hyx]
      by_cases hzy : z = y; · subst hzy; simp [hzx, hx, hyx.symm]
      obtain ⟨h1, h2, h3⟩ := hf'in z (Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, hz⟩⟩); have h1y : f' z ≠ y := (Finset.mem_erase.mp h1).1; have h1x : f' z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp h1).2).1; have h1s : f' z ∈ s := (Finset.mem_erase.mp (Finset.mem_erase.mp h1).2).2; simp [hzx, hzy, h1x, h1y, h1s, h2, h3]
    · have hzx : z ≠ x := fun h => hz (h ▸ hx); have hzy : z ≠ y := fun h => hz (h ▸ hys); have hzs' : z ∉ s' := fun h => hz (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2; simp [hzx, hzy, hf'out z hzs']
lemma exists_fpfInv_of_even_mult {K : Type*} {r : ℕ} (a : Fin (2 * r) → K) (heven : ∀ v : K, Even (Finset.univ.filter fun j : Fin (2 * r) => a j = v).card) : ∃ τ ∈ fpfInvolutions r, ∀ j, a (τ j) = a j := by
  let fib : K → Finset (Fin (2 * r)) := fun v => Finset.univ.filter fun j => a j = v; let g : K → Fin (2 * r) → Fin (2 * r) := fun v => Classical.choose (exists_fpfInv_on_finset (fib v) (heven v)); have hg : ∀ v, ∀ j ∈ fib v, g v j ∈ fib v ∧ g v (g v j) = j ∧ g v j ≠ j := fun v => (Classical.choose_spec (exists_fpfInv_on_finset (fib v) (heven v))).1; let f : Fin (2 * r) → Fin (2 * r) := fun j => g (a j) j; have hfa : ∀ j, a (f j) = a j := fun j => (Finset.mem_filter.mp (hg (a j) j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩)).1).2
  have hfinv : Function.LeftInverse f f := fun j => (by change g (a (f j)) (f j) = j; rw [hfa j]; exact (hg (a j) j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩)).2.1); have hffp : ∀ j, f j ≠ j := fun j => (hg (a j) j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩)).2.2; exact ⟨⟨f, f, hfinv, hfinv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfinv, hffp⟩, hfa⟩
lemma sum_quadChar_eq_zero {K : Type*} [Field K] [Fintype K] (h2 : (2 : K) ≠ 0) : ∑ x : K, UniversalWeil.quadChar x = 0 := by
  obtain ⟨ν, hν0, hνns⟩ := UniversalWeil.exists_nonsquare h2; have hqν : UniversalWeil.quadChar ν = -1 := (by unfold UniversalWeil.quadChar; simp [hν0, hνns])
  have hbij : ∑ x : K, UniversalWeil.quadChar (ν * x) = ∑ x : K, UniversalWeil.quadChar x :=
    Finset.sum_bij (fun x _ => ν * x) (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => mul_left_cancel₀ hν0 h)
      (fun y _ => ⟨ν⁻¹ * y, Finset.mem_univ _, by rw [← mul_assoc, mul_inv_cancel₀ hν0, one_mul]⟩) (fun _ _ => rfl)
  have hmul : ∑ x : K, UniversalWeil.quadChar (ν * x) = -(∑ x : K, UniversalWeil.quadChar x) := by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun x _ => by rw [UniversalWeil.quadChar_mul h2, hqν]; ring
  linarith
lemma S_P_quadratic_two_distinct {K : Type*} [Field K] [Fintype K] (h2 : (2 : K) ≠ 0) {u1 u2 : K} (hne : u1 ≠ u2) : UniversalWeil.S_P ((X + C u1) * (X + C u2)) = -1 := by
  unfold UniversalWeil.S_P; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (-u2))]; have hz : UniversalWeil.quadChar (((X + C u1) * (X + C u2)).eval (-u2)) = 0 := (by simp [UniversalWeil.quadChar]); rw [hz, zero_add]; have hsub : u1 - u2 ≠ 0 := sub_ne_zero.mpr hne
  have hbij : ∑ x ∈ Finset.univ.erase (-u2), UniversalWeil.quadChar (((X + C u1) * (X + C u2)).eval x) = ∑ y ∈ Finset.univ.erase (1 : K), UniversalWeil.quadChar y := by
    refine Finset.sum_bij (fun x _ => 1 + (u1 - u2) * (x + u2)⁻¹) ?_ ?_ ?_ ?_; · intro x hx; have hx0 : x + u2 ≠ 0 := fun h0 => (Finset.mem_erase.mp hx).1 (eq_neg_of_add_eq_zero_left h0); exact Finset.mem_erase.mpr ⟨fun h1 => mul_ne_zero hsub (inv_ne_zero hx0) (by linear_combination h1), Finset.mem_univ _⟩
    · intro x1 _ x2 _ heq; exact add_right_cancel (inv_injective (mul_left_cancel₀ hsub (add_left_cancel heq)))
    · intro y hy; have hy1 : y - 1 ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hy).1; refine ⟨-u2 + (u1 - u2) * (y - 1)⁻¹, Finset.mem_erase.mpr ⟨fun h0 => mul_ne_zero hsub (inv_ne_zero hy1) (by linear_combination h0), Finset.mem_univ _⟩, ?_⟩; have hden : (-u2 + (u1 - u2) * (y - 1)⁻¹) + u2 = (u1 - u2) * (y - 1)⁻¹ := (by ring); rw [hden, mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ hsub, one_mul]; ring
    · intro x hx; have hx0 : x + u2 ≠ 0 := fun h0 => (Finset.mem_erase.mp hx).1 (eq_neg_of_add_eq_zero_left h0)
      have hev : ((X + C u1) * (X + C u2)).eval x = (x + u2) ^ 2 * (1 + (u1 - u2) * (x + u2)⁻¹) := by
        simp only [eval_mul, eval_add, eval_X, eval_C]
        linear_combination -(u1 - u2) * (x + u2) * mul_inv_cancel₀ hx0
      rw [hev, UniversalWeil.quadChar_sq_mul h2 hx0]
  rw [hbij]; have hsum0 := sum_quadChar_eq_zero h2; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : K))] at hsum0; have hq1 : UniversalWeil.quadChar (1 : K) = 1 := (by unfold UniversalWeil.quadChar; simp [IsSquare.one]); linarith
lemma S_P_sub_oddSet_le {K : Type*} [Field K] [Fintype K] (h2 : (2 : K) ≠ 0) {r : ℕ} (a : Fin (2 * r) → K) : let mult : K → ℕ := fun v => (Finset.univ.filter fun j : Fin (2 * r) => a j = v).card
    let img : Finset K := Finset.univ.image a; let oddSet : Finset K := img.filter fun v => Odd (mult v)
    |UniversalWeil.S_P (∏ j : Fin (2 * r), (X + C (a j))) - UniversalWeil.S_P (∏ v ∈ oddSet, (X + C v))| ≤ ((img \ oddSet).card : ℤ) := by
  intro mult img oddSet; let evenSet : Finset K := img \ oddSet; let f : K[X] := ∏ j : Fin (2 * r), (X + C (a j)); let fOdd : K[X] := ∏ v ∈ oddSet, (X + C v)
  have hpt : ∀ x : K, x ∉ evenSet.image (fun v => -v) → UniversalWeil.quadChar (f.eval x) = UniversalWeil.quadChar (fOdd.eval x) := fun x hx => by
    have hf_eq : f.eval x = ∏ v ∈ img, (x + v) ^ (mult v) := by
      simp only [f, eval_prod, eval_add, eval_X, eval_C]; rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := img) (g := a) (fun j _ => Finset.mem_image_of_mem a (Finset.mem_univ j))]
      refine Finset.prod_congr rfl fun v _ => by
        calc ∏ j ∈ Finset.univ.filter fun j => a j = v, (x + a j) = ∏ _j ∈ Finset.univ.filter fun j => a j = v, (x + v) := Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
          _ = (x + v) ^ (mult v) := by simp [mult]
    have hfactor : f.eval x = (∏ v ∈ img, (x + v) ^ (mult v / 2)) ^ 2 * fOdd.eval x := by
      rw [hf_eq, ← Finset.prod_pow, show fOdd.eval x = ∏ v ∈ oddSet, (x + v) by simp [fOdd, eval_prod]]; rw [← Finset.prod_sdiff (Finset.filter_subset (fun v => Odd (mult v)) img), ← Finset.prod_sdiff (Finset.filter_subset (fun v => Odd (mult v)) img) (f := fun v => ((x + v) ^ (mult v / 2)) ^ 2)]
      have heq1 : ∏ v ∈ evenSet, (x + v) ^ mult v = ∏ v ∈ evenSet, ((x + v) ^ (mult v / 2)) ^ 2 := Finset.prod_congr rfl fun v hv => by rcases Finset.mem_sdiff.mp hv with ⟨hvi, hvno⟩; rcases Nat.not_odd_iff_even.mp (fun ho => hvno (Finset.mem_filter.mpr ⟨hvi, ho⟩)) with ⟨t, ht⟩; rw [← pow_mul]; congr 1; omega
      have heq2 : ∏ v ∈ oddSet, (x + v) ^ mult v = (∏ v ∈ oddSet, ((x + v) ^ (mult v / 2)) ^ 2) * (∏ v ∈ oddSet, (x + v)) := (by rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun v hv => ?_; rw [← pow_mul, ← pow_succ]; congr 1; rcases (Finset.mem_filter.mp hv).2 with ⟨t, ht⟩; omega); change (∏ v ∈ evenSet, (x + v) ^ mult v) * (∏ v ∈ oddSet, (x + v) ^ mult v) = ((∏ v ∈ evenSet, ((x + v) ^ (mult v / 2)) ^ 2) * (∏ v ∈ oddSet, ((x + v) ^ (mult v / 2)) ^ 2)) * (∏ v ∈ oddSet, (x + v)); rw [heq1, heq2]; ring
    by_cases hfOdd0 : fOdd.eval x = 0; · rw [hfactor, hfOdd0, mul_zero]
    have hsq_ne : (∏ v ∈ img, (x + v) ^ (mult v / 2)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]; intro v hv; apply pow_ne_zero; intro hxv0; by_cases hvo : v ∈ oddSet; · exact hfOdd0 (by simp [fOdd, eval_prod]; exact Finset.prod_eq_zero hvo hxv0)
      · exact hx (Finset.mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨hv, hvo⟩, by linear_combination -hxv0⟩)
    rw [hfactor, UniversalWeil.quadChar_sq_mul h2 hsq_ne]
  unfold UniversalWeil.S_P; rw [← Finset.sum_sub_distrib]
  calc |∑ x : K, (UniversalWeil.quadChar (f.eval x) - UniversalWeil.quadChar (fOdd.eval x))|
      ≤ ∑ x : K, |UniversalWeil.quadChar (f.eval x) - UniversalWeil.quadChar (fOdd.eval x)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x ∈ evenSet.image (fun v => -v), |UniversalWeil.quadChar (f.eval x) - UniversalWeil.quadChar (fOdd.eval x)| := by symm; refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by rw [hpt x hx, sub_self, abs_zero]
    _ ≤ ∑ _x ∈ evenSet.image (fun v => -v), (1 : ℤ) := Finset.sum_le_sum fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨v, hve, rfl⟩; rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hve).1 with ⟨j, _, hj⟩; have hfv : f.eval (-v) = 0 := (by simp only [f, eval_prod, eval_add, eval_X, eval_C]; exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj]; ring)); have hq0 : UniversalWeil.quadChar (f.eval (-v)) = 0 := (by simp [hfv, UniversalWeil.quadChar]); rw [hq0, zero_sub, abs_neg]; unfold UniversalWeil.quadChar; split_ifs <;> norm_num
    _ ≤ (evenSet.card : ℤ) := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast Finset.card_image_le
lemma local_S_P_unmatched_bound {K : Type*} [Field K] [Fintype K] (h2 : (2 : K) ≠ 0) {r : ℕ} (hr : 1 ≤ r) (a : Fin (2 * r) → K) (hnot : ¬ ∃ τ ∈ fpfInvolutions r, ∀ j, a (τ j) = a j) : |(UniversalWeil.S_P (∏ j : Fin (2 * r), (X + C (a j))) : ℝ)| ≤ (4 * r : ℝ) * Real.sqrt (Fintype.card K) := by
  let mult : K → ℕ := fun v => (Finset.univ.filter fun j : Fin (2 * r) => a j = v).card; let img : Finset K := Finset.univ.image a; let oddSet : Finset K := img.filter fun v => Odd (mult v); let evenSet : Finset K := img \ oddSet; have hsum_mult : ∑ v ∈ img, mult v = 2 * r := (by simpa [mult] using (Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin (2 * r)))) (t := img) (f := a) (fun j _ => Finset.mem_image_of_mem a (Finset.mem_univ j))).symm)
  have hodd_ne : oddSet.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; apply hnot; refine exists_fpfInv_of_even_mult a fun v => ?_; by_cases hv : v ∈ img; · by_contra hno; exact Finset.notMem_empty v (hemp ▸ Finset.mem_filter.mpr ⟨hv, Nat.not_even_iff_odd.mp hno⟩)
    · have hm0 : (Finset.univ.filter fun j : Fin (2 * r) => a j = v).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ h => hv (h ▸ Finset.mem_image_of_mem a (Finset.mem_univ j)))
      rw [hm0]; exact ⟨0, rfl⟩
  have hsplit : ∑ v ∈ evenSet, mult v + ∑ v ∈ oddSet, mult v = 2 * r := (by rw [← hsum_mult]; exact Finset.sum_sdiff (Finset.filter_subset _ _))
  have hodd_even_card : Even oddSet.card := by
    have hsum_mod : ∀ (s : Finset K) (g : K → ℕ), (∑ v ∈ s, g v) % 2 = (∑ v ∈ s, g v % 2) % 2 := fun s g => (by induction s using Finset.induction_on with | empty => simp | insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Nat.add_mod, ih]; omega)
    have h1 : ∑ v ∈ oddSet, mult v % 2 = oddSet.card := by
      calc ∑ v ∈ oddSet, mult v % 2 = ∑ _v ∈ oddSet, 1 := Finset.sum_congr rfl fun v hv => Nat.odd_iff.mp (Finset.mem_filter.mp hv).2
        _ = oddSet.card := by simp
    have h2' : ∑ v ∈ evenSet, mult v % 2 = 0 := Finset.sum_eq_zero fun v hv => by rcases Finset.mem_sdiff.mp hv with ⟨hvi, hvno⟩; exact Nat.even_iff.mp (Nat.not_odd_iff_even.mp fun ho => hvno (Finset.mem_filter.mpr ⟨hvi, ho⟩))
    have hmod : (∑ v ∈ evenSet, mult v + ∑ v ∈ oddSet, mult v) % 2 = oddSet.card % 2 := (by rw [Nat.add_mod, hsum_mod evenSet mult, hsum_mod oddSet mult, h1, h2', Nat.zero_mod, zero_add, Nat.mod_mod]); rw [hsplit] at hmod; exact Nat.even_iff.mpr (by omega)
  rcases hodd_even_card with ⟨kP, hkP⟩; have hkP_pos : 1 ≤ kP := (by have := Finset.card_pos.mpr hodd_ne; omega); have hcard_odd : oddSet.card = 2 * kP := (by omega)
  have hodd_ge : 2 * kP ≤ ∑ v ∈ oddSet, mult v := by
    calc 2 * kP = ∑ _v ∈ oddSet, 1 := by simp [hcard_odd]
      _ ≤ ∑ v ∈ oddSet, mult v := Finset.sum_le_sum fun v hv => by rcases (Finset.mem_filter.mp hv).2 with ⟨t, ht⟩; omega
  have hkP_le_r : kP ≤ r := (by omega)
  have heven_card_le : evenSet.card ≤ r - kP := by
    have hsum_even : 2 * evenSet.card ≤ ∑ v ∈ evenSet, mult v := by
      calc 2 * evenSet.card = ∑ _v ∈ evenSet, 2 := by simp [mul_comm]
        _ ≤ ∑ v ∈ evenSet, mult v := Finset.sum_le_sum fun v hv => by rcases Finset.mem_sdiff.mp hv with ⟨hvi, hvno⟩; rcases Nat.not_odd_iff_even.mp (fun ho => hvno (Finset.mem_filter.mpr ⟨hvi, ho⟩)) with ⟨t, ht⟩; rcases Finset.mem_image.mp hvi with ⟨j, _, rfl⟩; have hpos : 0 < mult (a j) := Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩; omega
    omega
  let fOdd : K[X] := ∏ v ∈ oddSet, (X + C v)
  have hfOdd_bnd : |(UniversalWeil.S_P fOdd : ℝ)| ≤ (2 * (kP - 1 : ℝ)) * Real.sqrt (Fintype.card K) + (2 * (kP : ℝ) - 1) := by
    let e : Fin (2 * kP) ≃ oddSet := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard_odd])).symm; have hfOdd_eq : fOdd = ∏ i : Fin (2 * kP), (X + C (e i).val) := (by dsimp only [fOdd]; rw [← Finset.prod_attach oddSet]; exact (Fintype.prod_equiv e (fun i => X + C (e i).val) (fun x => X + C x.val) fun _ => rfl).symm)
    by_cases hk1 : kP = 1; · subst hk1; let e2 : Fin 2 ≃ oddSet := e; have hne : (e2 0).val ≠ (e2 1).val := fun h => (by decide : (0 : Fin 2) ≠ 1) (e2.injective (Subtype.ext h)); have hprod2 : fOdd = (X + C (e2 0).val) * (X + C (e2 1).val) := (by rw [hfOdd_eq, Fin.prod_univ_two]); rw [hprod2, S_P_quadratic_two_distinct h2 hne]; norm_num
    · let g := kP - 1; have hg : 1 ≤ g := (by omega); have h2k : 2 * kP = 2 * g + 2 := (by omega); let b : Fin (2 * g + 2) → K := fun i => (e (Fin.cast h2k.symm i)).val; have hb_inj : Function.Injective b := fun i j h => Fin.ext (by simpa [Fin.val_cast] using congrArg Fin.val (e.injective (Subtype.ext h))); have hf_b : fOdd = ∏ i : Fin (2 * g + 2), (X + C (b i)) := by rw [hfOdd_eq]; exact Fintype.prod_equiv (finCongr h2k) _ _ fun i => by simp [b]
      have hweil := (UniversalWeil.even_degree_mobius_bridge h2 hg b hb_inj).2.2.2.2.2.1; rw [← hf_b] at hweil
      have hweil_r : |(UniversalWeil.S_P fOdd : ℝ)| ≤ (Nat.sqrt (4 * g ^ 2 * Fintype.card K) : ℝ) + 2 * (g : ℝ) + 1 := by
        have h' : |(UniversalWeil.S_P fOdd : ℝ)| ≤ ((Nat.sqrt (4 * g ^ 2 * Fintype.card K) + 2 * g + 1 : ℕ) : ℝ) := (by exact_mod_cast hweil)
        push_cast at h'; linarith
      have hsqrt_le : (Nat.sqrt (4 * g ^ 2 * Fintype.card K) : ℝ) ≤ (2 * g : ℝ) * Real.sqrt (Fintype.card K) := by
        have hns : (Nat.sqrt (4 * g ^ 2 * Fintype.card K) : ℝ) ^ 2 ≤ ((2 * g : ℝ) * Real.sqrt (Fintype.card K)) ^ 2 := (by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; have h1r : ((Nat.sqrt (4 * g ^ 2 * Fintype.card K) : ℝ)) ^ 2 ≤ (4 * g ^ 2 * Fintype.card K : ℝ) := (by exact_mod_cast Nat.sqrt_le' (4 * g ^ 2 * Fintype.card K)); linarith); nlinarith [Real.sqrt_nonneg (Fintype.card K : ℝ), Nat.cast_nonneg (α := ℝ) (Nat.sqrt (4 * g ^ 2 * Fintype.card K)), mul_nonneg (show (0 : ℝ) ≤ 2 * (g : ℝ) by positivity) (Real.sqrt_nonneg (Fintype.card K : ℝ))]
      have hg_r : (g : ℝ) = (kP : ℝ) - 1 := (by dsimp only [g]; rw [Nat.cast_sub hkP_pos]; simp); rw [hg_r] at hweil_r hsqrt_le; linarith
  have hdiff_r : |(UniversalWeil.S_P (∏ j : Fin (2 * r), (X + C (a j))) : ℝ) - (UniversalWeil.S_P fOdd : ℝ)| ≤ (r : ℝ) - (kP : ℝ) := by
    have h1 : |(UniversalWeil.S_P (∏ j : Fin (2 * r), (X + C (a j))) : ℝ) - (UniversalWeil.S_P fOdd : ℝ)| ≤ (evenSet.card : ℝ) := (by exact_mod_cast S_P_sub_oddSet_le h2 a)
    have h2' : (evenSet.card : ℝ) ≤ ((r - kP : ℕ) : ℝ) := (by exact_mod_cast heven_card_le); rw [Nat.cast_sub hkP_le_r] at h2'; exact le_trans h1 h2'
  have htri := abs_add_le ((UniversalWeil.S_P (∏ j : Fin (2 * r), (X + C (a j))) : ℝ) - (UniversalWeil.S_P fOdd : ℝ)) (UniversalWeil.S_P fOdd : ℝ); rw [sub_add_cancel] at htri; have hq_ge : (1 : ℝ) ≤ Real.sqrt (Fintype.card K) := (by simpa [Real.sqrt_one] using Real.sqrt_le_sqrt (by exact_mod_cast Fintype.card_pos (α := K) : (1 : ℝ) ≤ Fintype.card K)); have hkp_r : (kP : ℝ) ≤ (r : ℝ) := (by exact_mod_cast hkP_le_r); have hr_r : (1 : ℝ) ≤ (r : ℝ) := (by exact_mod_cast hr); nlinarith [Real.sqrt_nonneg (Fintype.card K : ℝ)]
/-- Generic `Fq[X]` finite set of polynomials of `degree < k` (cardinality `q^k`). -/
def polyDegLTFinsetFq (Fq : Type*) [Field Fq] [Fintype Fq] (k : ℕ) : Finset Fq[X] := Finset.univ.image fun v : Fin k → Fq => ∑ i : Fin k, monomial i.val (v i)
lemma mem_polyDegLTFinsetFq {Fq : Type*} [Field Fq] [Fintype Fq] {k : ℕ} {p : Fq[X]} : p ∈ polyDegLTFinsetFq Fq k ↔ p.degree < (k : WithBot ℕ) := by
  unfold polyDegLTFinsetFq; rw [Finset.mem_image]; constructor; · rintro ⟨v, _, rfl⟩; exact Polynomial.mem_degreeLT.mp ((AllMod3Lagrange.degreeLTLinearEquiv Fq k).symm v).2
  · intro hp; exact ⟨fun i => p.coeff i.val, Finset.mem_univ _, congr_arg Subtype.val ((AllMod3Lagrange.degreeLTLinearEquiv Fq k).symm_apply_apply ⟨p, Polynomial.mem_degreeLT.mpr hp⟩)⟩
lemma card_polyDegLTFinsetFq (Fq : Type*) [Field Fq] [Fintype Fq] (k : ℕ) : (polyDegLTFinsetFq Fq k).card = (Fintype.card Fq) ^ k := by unfold polyDegLTFinsetFq; have hinj : Function.Injective (fun v : Fin k → Fq => ∑ i : Fin k, monomial i.val (v i)) := fun _ _ h => (AllMod3Lagrange.degreeLTLinearEquiv Fq k).symm.injective (Subtype.ext h); rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
lemma polyDegLTFinsetFq_eq_F3 (k : ℕ) : polyDegLTFinsetFq (ZMod 3) k = AllMod3Lagrange.polyDegLTFinset k := by ext p; rw [mem_polyDegLTFinsetFq, AllMod3Lagrange.mem_polyDegLTFinset]
/-- Generic `Fq[X]` finite set of monic polynomials of exact degree `d` (cardinality `q^d`). -/
def monicsFinsetFq (Fq : Type*) [Field Fq] [Fintype Fq] (d : ℕ) : Finset Fq[X] := (polyDegLTFinsetFq Fq d).image fun r => X ^ d + r
lemma mem_monicsFinsetFq {Fq : Type*} [Field Fq] [Fintype Fq] {d : ℕ} {f : Fq[X]} : f ∈ monicsFinsetFq Fq d ↔ f.Monic ∧ f.natDegree = d := by
  unfold monicsFinsetFq; rw [Finset.mem_image]; constructor; · rintro ⟨r, hr, rfl⟩; have hlt' : r.degree < (X ^ d : Fq[X]).degree := (by rw [degree_eq_natDegree (monic_X_pow d).ne_zero, natDegree_X_pow]; exact mem_polyDegLTFinsetFq.mp hr); exact ⟨(monic_X_pow d).add_of_left hlt', by rw [natDegree_add_eq_left_of_degree_lt hlt', natDegree_X_pow]⟩
  · rintro ⟨hfm, hfd⟩; refine ⟨f - X ^ d, mem_polyDegLTFinsetFq.mpr ?_, by ring⟩; rw [Polynomial.degree_lt_iff_coeff_zero]; intro k hk; rw [coeff_sub, coeff_X_pow]; by_cases hkd : k = d
    · subst hkd; simp only [↓reduceIte]; rw [← hfd, hfm.coeff_natDegree, sub_self]
    · rw [ite_eq_right_iff.mpr (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sub_self]
lemma card_monicsFinsetFq (Fq : Type*) [Field Fq] [Fintype Fq] (d : ℕ) : (monicsFinsetFq Fq d).card = (Fintype.card Fq) ^ d := by unfold monicsFinsetFq; rw [Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h), card_polyDegLTFinsetFq]
lemma monicsFinsetFq_eq_F3 (d : ℕ) : monicsFinsetFq (ZMod 3) d = AllMod3Lagrange.monicsFinset d := by ext f; rw [mem_monicsFinsetFq, AllMod3Lagrange.mem_monicsFinset]
/-- Centered ultrametric polynomial ball `c + Fq[X]_{< k}` (cardinality `q^k`). -/
def polyBallFq {Fq : Type*} [Field Fq] [Fintype Fq] (c : Fq[X]) (k : ℕ) : Finset Fq[X] := (polyDegLTFinsetFq Fq k).image fun u => c + u
lemma card_polyBallFq {Fq : Type*} [Field Fq] [Fintype Fq] (c : Fq[X]) (k : ℕ) : (polyBallFq c k).card = (Fintype.card Fq) ^ k := by unfold polyBallFq; rw [Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h), card_polyDegLTFinsetFq]
lemma mem_polyBallFq {Fq : Type*} [Field Fq] [Fintype Fq] {c : Fq[X]} {k : ℕ} {f : Fq[X]} : f ∈ polyBallFq c k ↔ (f - c).degree < (k : WithBot ℕ) := by
  unfold polyBallFq; rw [Finset.mem_image]; constructor; · rintro ⟨u, hu, rfl⟩; simpa only [add_sub_cancel_left] using mem_polyDegLTFinsetFq.mp hu
  · intro hf; exact ⟨f - c, mem_polyDegLTFinsetFq.mpr hf, by ring⟩
lemma prod_toFinset_factors_eq {Fq : Type*} [Field Fq] [DecidableEq Fq] {M : Fq[X]} (hMm : M.Monic) (hMsf : Squarefree M) : ∏ P ∈ (normalizedFactors M).toFinset, P = M := by change ((normalizedFactors M).toFinset.val.map id).prod = M; rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (nodup_normalizedFactors_of_squarefree_gen hMm.ne_zero hMsf), Multiset.map_id, prod_normalizedFactors_eq_of_monic_gen hMm]
lemma natDegree_prod_factors_eq {Fq : Type*} [Field Fq] [DecidableEq Fq] {M : Fq[X]} (hMm : M.Monic) (hMsf : Squarefree M) : ∑ P ∈ (normalizedFactors M).toFinset, P.natDegree = M.natDegree := by
  conv_rhs => rw [← prod_toFinset_factors_eq hMm hMsf]
  exact (Polynomial.natDegree_prod _ _ fun P hP => (irreducible_of_normalized_factor P (Multiset.mem_toFinset.mp hP)).ne_zero).symm
lemma isCoprime_of_distinct_monic_irred {Fq : Type*} [Field Fq] {P Q : Fq[X]} (hPm : P.Monic) (hPi : Irreducible P) (hQm : Q.Monic) (hQi : Irreducible Q) (hne : P ≠ Q) : IsCoprime P Q := by
  refine EuclideanDomain.isCoprime_of_dvd (fun h => hPi.ne_zero h.1) fun p hp _ hpP hpQ => ?_
  have hP' : Associated p P := by
    rcases hpP with ⟨q, hq⟩; rcases hPi.isUnit_or_isUnit hq with hpu | hqu; · exact absurd hpu hp
    · exact ⟨hqu.unit, by simpa using hq.symm⟩
  have hQ' : Associated p Q := by
    rcases hpQ with ⟨q, hq⟩; rcases hQi.isUnit_or_isUnit hq with hpu | hqu; · exact absurd hpu hp
    · exact ⟨hqu.unit, by simpa using hq.symm⟩
  exact hne (monic_eq_of_associated_gen hPm hQm (hP'.symm.trans hQ'))
lemma crt_sum_prod_quadPolyChar {Fq : Type*} [Field Fq] [DecidableEq Fq] [Fintype Fq] (h2 : (2 : Fq) ≠ 0) {M : Fq[X]} (hMm : M.Monic) (hMsf : Squarefree M) {r : ℕ} (b : Fin (2 * r) → Fq[X]) : ∑ x ∈ polyDegLTFinsetFq Fq M.natDegree, ∏ j : Fin (2 * r), quadPolyChar (x + b j) M = ∏ P ∈ (normalizedFactors M).toFinset, if hPi : Irreducible P then let _ : Fact (Irreducible P) := ⟨hPi⟩
          have : Module.Finite Fq (AdjoinRoot P) := (AdjoinRoot.powerBasis hPi.ne_zero).finite; have : Finite (AdjoinRoot P) := Module.finite_of_finite Fq; let _ : Fintype (AdjoinRoot P) := Fintype.ofFinite (AdjoinRoot P)
          UniversalWeil.S_P (K := AdjoinRoot P) (∏ j : Fin (2 * r), ((Polynomial.X : (AdjoinRoot P)[X]) + Polynomial.C (AdjoinRoot.mk P (b j))))
        else 0 := by
  let S : Finset Fq[X] := (normalizedFactors M).toFinset; let R := ∀ P : S, AdjoinRoot P.1; have hfin : ∀ P : S, Finite (AdjoinRoot P.1) := fun P => (by have hPi : Irreducible P.1 := irreducible_of_normalized_factor P.1 (Multiset.mem_toFinset.mp P.2); have : Fact (Irreducible P.1) := ⟨hPi⟩; have : Module.Finite Fq (AdjoinRoot P.1) := (AdjoinRoot.powerBasis hPi.ne_zero).finite; exact Module.finite_of_finite Fq)
  let _ : ∀ P : S, Fintype (AdjoinRoot P.1) := fun P => Fintype.ofFinite (AdjoinRoot P.1); let _ : Fintype R := Pi.instFintype; let φ : polyDegLTFinsetFq Fq M.natDegree → R := fun x P => AdjoinRoot.mk P.1 x.1
  have hφ_inj : Function.Injective φ := fun x1 x2 heq => by
    have hdvd_all : ∀ P ∈ S, P ∣ x1.1 - x2.1 := fun P hP => (by have hP_eq : AdjoinRoot.mk P x1.1 = AdjoinRoot.mk P x2.1 := congrFun heq ⟨P, hP⟩; exact AdjoinRoot.mk_eq_zero.mp (by rw [map_sub, hP_eq, sub_self]))
    have hprod_dvd : (∏ P ∈ S, P) ∣ x1.1 - x2.1 := by
      have haux : ∀ T : Finset Fq[X], T ⊆ S → (∏ P ∈ T, P) ∣ x1.1 - x2.1 := fun T => by
        induction T using Finset.induction_on with
        | empty => intro _; simp
        | insert P T' hPT' ih =>
          intro hsub; rw [Finset.prod_insert hPT']; have hPi := irreducible_of_normalized_factor P (Multiset.mem_toFinset.mp (hsub (Finset.mem_insert_self P T'))); have hPm := monic_of_mem_normalizedFactors_gen (Multiset.mem_toFinset.mp (hsub (Finset.mem_insert_self P T')))
          have hcop : IsCoprime P (∏ Q ∈ T', Q) := IsCoprime.prod_right fun Q hQT' =>
            isCoprime_of_distinct_monic_irred hPm hPi
              (monic_of_mem_normalizedFactors_gen (Multiset.mem_toFinset.mp (hsub (Finset.mem_insert_of_mem hQT'))))
              (irreducible_of_normalized_factor Q (Multiset.mem_toFinset.mp (hsub (Finset.mem_insert_of_mem hQT'))))
              (fun h => hPT' (h ▸ hQT'))
          exact hcop.mul_dvd (hdvd_all P (hsub (Finset.mem_insert_self P T')))
            (ih (Finset.Subset.trans (Finset.subset_insert P T') hsub))
      exact haux S (Finset.Subset.refl S)
    rw [prod_toFinset_factors_eq hMm hMsf] at hprod_dvd; have hlt : (x1.1 - x2.1).degree < (M.natDegree : WithBot ℕ) := lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt (mem_polyDegLTFinsetFq.mp x1.2) (mem_polyDegLTFinsetFq.mp x2.2)); apply Subtype.ext; by_contra hne; have hsub0 : x1.1 - x2.1 ≠ 0 := sub_ne_zero.mpr hne; have hle := Polynomial.natDegree_le_of_dvd hprod_dvd hsub0; rw [Polynomial.degree_eq_natDegree hsub0] at hlt; have : (x1.1 - x2.1).natDegree < M.natDegree := WithBot.coe_lt_coe.mp hlt; omega
  have hcard_eq : Fintype.card (polyDegLTFinsetFq Fq M.natDegree) = Fintype.card R := (by rw [Fintype.card_coe, card_polyDegLTFinsetFq, Fintype.card_pi]; have hprod_card : ∏ P : S, Fintype.card (AdjoinRoot P.1) = ∏ P ∈ S, (Fintype.card Fq) ^ P.natDegree := (by rw [← Finset.prod_attach S]; refine Finset.prod_congr rfl fun P _ => ?_; have : Fact (Irreducible P.1) := ⟨irreducible_of_normalized_factor P.1 (Multiset.mem_toFinset.mp P.2)⟩; rw [← Nat.card_eq_fintype_card, card_adjoinRoot_eq]); rw [hprod_card, Finset.prod_pow_eq_pow_sum, natDegree_prod_factors_eq hMm hMsf])
  let e : polyDegLTFinsetFq Fq M.natDegree ≃ R := Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard_eq⟩)
  let gLoc : (P : S) → AdjoinRoot P.1 → ℤ := fun P a =>
    let hPi : Irreducible P.1 := irreducible_of_normalized_factor P.1 (Multiset.mem_toFinset.mp P.2); let _ : Fact (Irreducible P.1) := ⟨hPi⟩
    UniversalWeil.quadChar ((∏ j : Fin (2 * r), ((Polynomial.X : (AdjoinRoot P.1)[X]) + Polynomial.C (AdjoinRoot.mk P.1 (b j)))).eval a)
  have hsum_eq : ∑ x ∈ polyDegLTFinsetFq Fq M.natDegree, ∏ j : Fin (2 * r), quadPolyChar (x + b j) M = ∑ y : R, ∏ P : S, gLoc P (y P) := by
    rw [← Finset.sum_attach (polyDegLTFinsetFq Fq M.natDegree)]; refine Fintype.sum_equiv e _ _ fun x => ?_
    have h1 : ∀ j : Fin (2 * r), quadPolyChar (x.1 + b j) M = ∏ P : S, let hPi : Irreducible P.1 := irreducible_of_normalized_factor P.1 (Multiset.mem_toFinset.mp P.2)
          let _ : Fact (Irreducible P.1) := ⟨hPi⟩; UniversalWeil.quadChar (AdjoinRoot.mk P.1 (x.1 + b j)) := fun j => by
      rw [quadPolyChar_prod_factors_squarefree hMm hMsf, ← Finset.prod_attach S]; refine Finset.prod_congr rfl fun P _ => by have hPi : Irreducible P.1 := irreducible_of_normalized_factor P.1 (Multiset.mem_toFinset.mp P.2); simp [hPi]
    simp_rw [h1]; rw [Finset.prod_comm]; refine Finset.prod_congr rfl fun P _ => ?_; have hPi : Irreducible P.1 := irreducible_of_normalized_factor P.1 (Multiset.mem_toFinset.mp P.2); have : Fact (Irreducible P.1) := ⟨hPi⟩; have : Module.Finite Fq (AdjoinRoot P.1) := (AdjoinRoot.powerBasis hPi.ne_zero).finite; have : Finite (AdjoinRoot P.1) := Module.finite_of_finite Fq; let _ : Fintype (AdjoinRoot P.1) := Fintype.ofFinite (AdjoinRoot P.1)
    have hqprod : ∀ (s : Finset (Fin (2 * r))) (g : Fin (2 * r) → AdjoinRoot P.1), ∏ j ∈ s, UniversalWeil.quadChar (g j) = UniversalWeil.quadChar (∏ j ∈ s, g j) := fun s g => (by induction s using Finset.induction_on with | empty => simp [UniversalWeil.quadChar, IsSquare.one] | insert a t ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, UniversalWeil.quadChar_mul (two_ne_zero_adjoinRoot h2), ih])
    dsimp only [gLoc]; rw [hqprod]; congr 1; simp only [eval_prod, eval_add, eval_X, eval_C]; exact Finset.prod_congr rfl fun j _ => by rw [map_add]; rfl
  rw [hsum_eq, ← Fintype.prod_sum gLoc, ← Finset.prod_attach S]; refine Finset.prod_congr rfl fun P _ => ?_; have hPi : Irreducible P.1 := irreducible_of_normalized_factor P.1 (Multiset.mem_toFinset.mp P.2); simp only [hPi, ↓reduceDIte]; unfold UniversalWeil.S_P; exact Finset.sum_congr rfl fun _ _ => rfl
lemma exists_distinct_roots_splittingField_Fq {Fq : Type*} [Field Fq] [Fintype Fq] {d : Fq[X]} {δ : ℕ} (hd_sf : Squarefree d) (hd_deg : d.natDegree = δ) : ∃ α : Fin δ → d.SplittingField, Function.Injective α ∧ ∀ i : Fin δ, (d.map (algebraMap Fq d.SplittingField)).eval (α i) = 0 := by
  let dK := d.map (algebraMap Fq d.SplittingField); have hsep : d.Separable := UniversalWeil.isCoprime_derivative_of_squarefree hd_sf; have hnodup : dK.roots.Nodup := Polynomial.nodup_roots hsep.map; have hcard : dK.roots.toFinset.card = δ := (by rw [Multiset.toFinset_card_of_nodup hnodup, ← (Polynomial.SplittingField.splits d).natDegree_eq_card_roots, Polynomial.natDegree_map_eq_of_injective (algebraMap Fq d.SplittingField).injective, hd_deg]); let e : Fin δ ≃ dK.roots.toFinset := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  exact ⟨fun i => (e i).val, fun _ _ h => e.injective (Subtype.ext h), fun i => (Polynomial.mem_roots (Polynomial.map_ne_zero hd_sf.ne_zero)).mp (Multiset.mem_toFinset.mp (e i).2)⟩
lemma card_matching_subspace_le_Fq {Fq K : Type*} [Field Fq] [Fintype Fq] [Field K] [Algebra Fq K] {r δ : ℕ} (m : ℕ) {α : Fin δ → K} (hα : Function.Injective α) {σ : Fin δ → Equiv.Perm (Fin (2 * r))} (hinv : ∀ i j, σ i (σ i j) = j) (hfp : ∀ i j, σ i j ≠ j) : Nat.card (AllMod3Lagrange.matchingSubspaceBase Fq K m α σ) ≤ if δ ≤ m then (Fintype.card Fq) ^ (2 * r * m - r * δ) else (Fintype.card Fq) ^ (r * m) := by
  have : Module.Finite Fq (Polynomial.degreeLT Fq m) := AllMod3Lagrange.finite_degreeLT Fq m; have : Finite (AllMod3Lagrange.matchingSubspaceBase Fq K m α σ) := Module.finite_of_finite Fq; let _ : Fintype (AllMod3Lagrange.matchingSubspaceBase Fq K m α σ) := Fintype.ofFinite _; rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := Fq)]; have hfr := AllMod3Lagrange.finrank_matching_base_le Fq K m hα hinv hfp; have h2rm : 2 * r * m = r * m + r * m := (by ring); split_ifs with hdm
  · exact Nat.pow_le_pow_right Fintype.card_pos (le_trans hfr (max_le (by have := Nat.mul_le_mul_left r hdm; omega) le_rfl))
  · exact Nat.pow_le_pow_right Fintype.card_pos (le_trans hfr (max_le le_rfl (by have := Nat.mul_le_mul_left r (le_of_not_ge hdm); omega)))
lemma card_cover_le_opaque {Fq K : Type*} [Field Fq] [Fintype Fq] [Field K] [Algebra Fq K] {m r δ : ℕ} {T : Finset Fq[X]} (α : Fin δ → K) (hα_inj : Function.Injective α) (pickP : Fin δ → Fq[X]) (hpickP : ∀ i, pickP i ∈ T ∧ ((pickP i).map (algebraMap Fq K)).eval (α i) = 0) (τf : T → Equiv.Perm (Fin (2 * r))) (hτf : ∀ P : T, τf P ∈ fpfInvolutions r) : let tuples : Finset (Fin (2 * r) → Fq[X]) := Fintype.piFinset fun _ : Fin (2 * r) => polyDegLTFinsetFq Fq m
    (tuples.filter fun b => ∀ P : T, ∀ j, P.1 ∣ b (τf P j) - b j).card ≤ if δ ≤ m then (Fintype.card Fq) ^ (2 * r * m - r * δ) else (Fintype.card Fq) ^ (r * m) := by
  intro tuples; let σ : Fin δ → Equiv.Perm (Fin (2 * r)) := fun i => τf ⟨pickP i, (hpickP i).1⟩; have hinv : ∀ i j, σ i (σ i j) = j := fun i j => (Finset.mem_filter.mp (hτf ⟨pickP i, (hpickP i).1⟩)).2.1 j; have hfp : ∀ i j, σ i j ≠ j := fun i j => (Finset.mem_filter.mp (hτf ⟨pickP i, (hpickP i).1⟩)).2.2 j; have : Module.Finite Fq (Polynomial.degreeLT Fq m) := AllMod3Lagrange.finite_degreeLT Fq m; have : Finite (AllMod3Lagrange.matchingSubspaceBase Fq K m α σ) := Module.finite_of_finite Fq; let S_cov := tuples.filter fun b => ∀ P : T, ∀ j, P.1 ∣ b (τf P j) - b j
  let emb : S_cov → AllMod3Lagrange.matchingSubspaceBase Fq K m α σ := fun ⟨b, hb⟩ => (by rcases Finset.mem_filter.mp hb with ⟨hbt, hdiv⟩; refine ⟨fun j => ⟨b j, Polynomial.mem_degreeLT.mpr (mem_polyDegLTFinsetFq.mp (Fintype.mem_piFinset.mp hbt j))⟩, fun i j => ?_⟩; rcases hdiv ⟨pickP i, (hpickP i).1⟩ j with ⟨qP, hqP⟩; have hev := congrArg (fun p : Fq[X] => (p.map (algebraMap Fq K)).eval (α i)) hqP; simp only [Polynomial.map_sub, Polynomial.map_mul, eval_sub, eval_mul, (hpickP i).2, zero_mul] at hev; exact (sub_eq_zero.mp hev).symm)
  have hemb_inj : Function.Injective emb := fun ⟨b1, _⟩ ⟨b2, _⟩ heq => Subtype.ext (funext fun j => congrArg Subtype.val (congrFun (congrArg Subtype.val heq) j)); have hcard_emb : S_cov.card ≤ Nat.card (AllMod3Lagrange.matchingSubspaceBase Fq K m α σ) := (by let _ : Fintype (AllMod3Lagrange.matchingSubspaceBase Fq K m α σ) := Fintype.ofFinite _; rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]; exact Fintype.card_le_of_injective emb hemb_inj); exact le_trans hcard_emb (card_matching_subspace_le_Fq m hα_inj hinv hfp)
lemma matching_fiber_card_le {Fq : Type*} [Field Fq] [DecidableEq Fq] [Fintype Fq] {M : Fq[X]} (hMm : M.Monic) (hMsf : Squarefree M) (m r : ℕ) {T : Finset Fq[X]} (hTsub : T ⊆ (normalizedFactors M).toFinset) : let tuples : Finset (Fin (2 * r) → Fq[X]) := Fintype.piFinset fun _ : Fin (2 * r) => polyDegLTFinsetFq Fq m
    let δ := ∑ P ∈ T, P.natDegree
    (tuples.filter fun b => ∀ P ∈ T, ∃ τ ∈ fpfInvolutions r, ∀ j, P ∣ b (τ j) - b j).card ≤ (AllMod3Lagrange.doubleFactorialOdd r) ^ T.card * (if δ ≤ m then (Fintype.card Fq) ^ (2 * r * m - r * δ) else (Fintype.card Fq) ^ (r * m)) := by
  intro tuples δ; let dT : Fq[X] := ∏ P ∈ T, P; have hdT_sf : Squarefree dT := Squarefree.squarefree_of_dvd (by rw [← prod_toFinset_factors_eq hMm hMsf]; exact Finset.prod_dvd_prod_of_subset T _ id hTsub) hMsf; have hdT_deg : dT.natDegree = δ := Polynomial.natDegree_prod T id fun P hP => (irreducible_of_normalized_factor P (Multiset.mem_toFinset.mp (hTsub hP))).ne_zero; obtain ⟨α, hα_inj, hα_root⟩ := exists_distinct_roots_splittingField_Fq hdT_sf hdT_deg
  have hroot_P : ∀ i : Fin δ, ∃ P ∈ T, (P.map (algebraMap Fq dT.SplittingField)).eval (α i) = 0 := fun i => (by have h0 := hα_root i; simp only [dT, Polynomial.map_prod, eval_prod] at h0; exact Finset.prod_eq_zero_iff.mp h0); let pickP : Fin δ → Fq[X] := fun i => Classical.choose (hroot_P i); have hpickP : ∀ i, pickP i ∈ T ∧ ((pickP i).map (algebraMap Fq dT.SplittingField)).eval (α i) = 0 := fun i => Classical.choose_spec (hroot_P i); let tauSpace : Finset (T → Equiv.Perm (Fin (2 * r))) := Fintype.piFinset fun _ : T => fpfInvolutions r
  let cover : (T → Equiv.Perm (Fin (2 * r))) → Finset (Fin (2 * r) → Fq[X]) := fun τf => tuples.filter fun b => ∀ P : T, ∀ j, P.1 ∣ b (τf P j) - b j
  have hcov : tuples.filter (fun b => ∀ P ∈ T, ∃ τ ∈ fpfInvolutions r, ∀ j, P ∣ b (τ j) - b j) ⊆ tauSpace.biUnion cover := fun b hb => (by rcases Finset.mem_filter.mp hb with ⟨hbt, hall⟩; let τf : T → Equiv.Perm (Fin (2 * r)) := fun P => Classical.choose (hall P.1 P.2); have hτf : ∀ P : T, τf P ∈ fpfInvolutions r ∧ ∀ j, P.1 ∣ b (τf P j) - b j := fun P => Classical.choose_spec (hall P.1 P.2); exact Finset.mem_biUnion.mpr ⟨τf, Fintype.mem_piFinset.mpr fun P => (hτf P).1, Finset.mem_filter.mpr ⟨hbt, fun P => (hτf P).2⟩⟩)
  calc (tuples.filter _).card ≤ ∑ τf ∈ tauSpace, (cover τf).card := le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
    _ ≤ ∑ _τf ∈ tauSpace, (if δ ≤ m then (Fintype.card Fq) ^ (2 * r * m - r * δ) else (Fintype.card Fq) ^ (r * m)) := Finset.sum_le_sum fun τf hτf => card_cover_le_opaque α hα_inj pickP hpickP τf (Fintype.mem_piFinset.mp hτf)
    _ = tauSpace.card * _ := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (AllMod3Lagrange.doubleFactorialOdd r) ^ T.card * _ := by apply Nat.mul_le_mul_right; have htau : tauSpace.card = (fpfInvolutions r).card ^ T.card := (by dsimp only [tauSpace]; rw [Fintype.card_piFinset]; simp); rw [htau]; exact Nat.pow_le_pow_left (card_fpfInvolutions_le r) T.card
lemma prod_abs_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ) (h : ∀ i ∈ s, |f i| ≤ g i) : ∏ i ∈ s, |f i| ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]; have ha_le := h a (Finset.mem_insert_self a t); have hga : 0 ≤ g a := le_trans (abs_nonneg _) ha_le
    exact mul_le_mul ha_le (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
      (Finset.prod_nonneg fun _ _ => abs_nonneg _) hga
lemma local_prod_matched_unmatched_le {Fq : Type*} [Field Fq] [DecidableEq Fq] [Fintype Fq] (h2 : (2 : Fq) ≠ 0) {M : Fq[X]} (hMm : M.Monic) (hMsf : Squarefree M) {r : ℕ} (hr : 1 ≤ r) (b : Fin (2 * r) → Fq[X]) : let q : ℝ := Fintype.card Fq
    let S : Finset Fq[X] := (normalizedFactors M).toFinset; let T : Finset Fq[X] := S.filter fun P => ∃ τ ∈ fpfInvolutions r, ∀ j, P ∣ b (τ j) - b j
    |((∑ x ∈ polyDegLTFinsetFq Fq M.natDegree, ∏ j : Fin (2 * r), quadPolyChar (x + b j) M : ℤ) : ℝ)| ≤ (∏ P ∈ T, q ^ P.natDegree) * (∏ P ∈ S \ T, (4 * r : ℝ) * Real.sqrt (q ^ P.natDegree)) := by
  intro q S T; rw [crt_sum_prod_quadPolyChar h2 hMm hMsf b]; push_cast; rw [Finset.abs_prod]; rw [← Finset.prod_sdiff (Finset.filter_subset (fun P => ∃ τ ∈ fpfInvolutions r, ∀ j, P ∣ b (τ j) - b j) S), mul_comm]; refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _) (Finset.prod_nonneg fun _ _ => by positivity)
  · refine prod_abs_le_prod T _ _ fun P hP => ?_; have hPi : Irreducible P := irreducible_of_normalized_factor P (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hP).1); simp only [hPi, ↓reduceDIte]; have : Fact (Irreducible P) := ⟨hPi⟩; have : Module.Finite Fq (AdjoinRoot P) := (AdjoinRoot.powerBasis hPi.ne_zero).finite; have : Finite (AdjoinRoot P) := Module.finite_of_finite Fq; let _ : Fintype (AdjoinRoot P) := Fintype.ofFinite (AdjoinRoot P)
    have hcardK : (Fintype.card (AdjoinRoot P) : ℝ) = q ^ P.natDegree := (by have := card_adjoinRoot_eq (Fq := Fq) (P := P); rw [Nat.card_eq_fintype_card] at this; dsimp only [q]; exact_mod_cast this)
    calc |(UniversalWeil.S_P (∏ j : Fin (2 * r), (X + C (AdjoinRoot.mk P (b j)))) : ℝ)|
        ≤ ∑ x : AdjoinRoot P, |(UniversalWeil.quadChar ((∏ j : Fin (2 * r), (X + C (AdjoinRoot.mk P (b j)))).eval x) : ℝ)| := by
          unfold UniversalWeil.S_P; push_cast; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : AdjoinRoot P, (1 : ℝ) := Finset.sum_le_sum fun x _ => by unfold UniversalWeil.quadChar; split_ifs <;> norm_num
      _ = q ^ P.natDegree := by simp [hcardK]
  · refine prod_abs_le_prod (S \ T) _ _ fun P hP => ?_; rcases Finset.mem_sdiff.mp hP with ⟨hPS, hPnot⟩; have hPi : Irreducible P := irreducible_of_normalized_factor P (Multiset.mem_toFinset.mp hPS); simp only [hPi, ↓reduceDIte]; have : Fact (Irreducible P) := ⟨hPi⟩; have : Module.Finite Fq (AdjoinRoot P) := (AdjoinRoot.powerBasis hPi.ne_zero).finite; have : Finite (AdjoinRoot P) := Module.finite_of_finite Fq; let _ : Fintype (AdjoinRoot P) := Fintype.ofFinite (AdjoinRoot P)
    have hcardK : (Fintype.card (AdjoinRoot P) : ℝ) = q ^ P.natDegree := (by have := card_adjoinRoot_eq (Fq := Fq) (P := P); rw [Nat.card_eq_fintype_card] at this; dsimp only [q]; exact_mod_cast this); have hnot_K : ¬ ∃ τ ∈ fpfInvolutions r, ∀ j, AdjoinRoot.mk P (b (τ j)) = AdjoinRoot.mk P (b j) := (by rintro ⟨τ, hτ, heq⟩; exact hPnot (Finset.mem_filter.mpr ⟨hPS, ⟨τ, hτ, fun j => AdjoinRoot.mk_eq_zero.mp (by rw [map_sub, heq j, sub_self])⟩⟩)); simpa [hcardK] using local_S_P_unmatched_bound (two_ne_zero_adjoinRoot h2) hr (fun j => AdjoinRoot.mk P (b j)) hnot_K
/-- Composite `2r`-th character-sum moment `W_{2r}(M, m)` over any odd-char finite field `Fq`. -/
def W2rFq {Fq : Type*} [Field Fq] [DecidableEq Fq] [Fintype Fq] (M : Fq[X]) (m r : ℕ) : ℝ := ∑ x ∈ polyDegLTFinsetFq Fq M.natDegree, (∑ b ∈ polyDegLTFinsetFq Fq m, (quadPolyChar (x + b) M : ℝ)) ^ (2 * r)
/-- **Bridge `B2` Generic Theorem**: Unconditional Galois-orbit composite `2r`-th moment bound for ANY odd-characteristic finite field `Fq` (`(2 : Fq) ≠ 0`), monic squarefree `M : Fq[X]`, and `r ≥ 1`. -/
theorem composite_W2r_bound_gen {Fq : Type*} [Field Fq] [DecidableEq Fq] [Fintype Fq] (h2 : (2 : Fq) ≠ 0) {M : Fq[X]} (hMm : M.Monic) (hMsf : Squarefree M) (m : ℕ) {r : ℕ} (hr : 1 ≤ r) : let q : ℝ := Fintype.card Fq
    let Q : ℝ := q ^ M.natDegree; let B : ℝ := q ^ m; let C_r : ℝ := (AllMod3Lagrange.doubleFactorialOdd r : ℝ) + (4 * r : ℝ)
    W2rFq M m r ≤ C_r ^ (normalizedFactors M).toFinset.card * (B ^ r * Q + B ^ (2 * r) * Real.sqrt Q) := by
  intro q Q B C_r; let S : Finset Fq[X] := (normalizedFactors M).toFinset; let tuples : Finset (Fin (2 * r) → Fq[X]) := Fintype.piFinset fun _ : Fin (2 * r) => polyDegLTFinsetFq Fq m; let matchSet : (Fin (2 * r) → Fq[X]) → Finset Fq[X] := fun b => S.filter fun P => ∃ τ ∈ fpfInvolutions r, ∀ j, P ∣ b (τ j) - b j
  have hexpand : W2rFq M m r = ∑ b ∈ tuples, ((∑ x ∈ polyDegLTFinsetFq Fq M.natDegree, ∏ j : Fin (2 * r), quadPolyChar (x + b j) M : ℤ) : ℝ) := by
    unfold W2rFq; have hpow : ∀ x : Fq[X], (∑ b ∈ polyDegLTFinsetFq Fq m, (quadPolyChar (x + b) M : ℝ)) ^ (2 * r) = ∑ b ∈ tuples, ∏ j : Fin (2 * r), (quadPolyChar (x + b j) M : ℝ) := fun x => (by have h1 : (∑ b ∈ polyDegLTFinsetFq Fq m, (quadPolyChar (x + b) M : ℝ)) ^ (2 * r) = ∏ _j : Fin (2 * r), ∑ b ∈ polyDegLTFinsetFq Fq m, (quadPolyChar (x + b) M : ℝ) := (by simp); rw [h1]; exact (Finset.prod_univ_sum (fun _ : Fin (2 * r) => polyDegLTFinsetFq Fq m) (fun _ b => (quadPolyChar (x + b) M : ℝ))))
    simp_rw [hpow]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => by push_cast; rfl
  have hq1 : (1 : ℝ) ≤ q := (by dsimp only [q]; exact Nat.one_le_cast.mpr Fintype.card_pos)
  have hterm : ∀ T ∈ S.powerset, ((tuples.filter fun b => matchSet b = T).card : ℝ) * ((∏ P ∈ T, q ^ P.natDegree) * (∏ P ∈ S \ T, (4 * r : ℝ) * Real.sqrt (q ^ P.natDegree))) ≤ ((∏ _P ∈ T, (AllMod3Lagrange.doubleFactorialOdd r : ℝ)) * (∏ _P ∈ S \ T, (4 * r : ℝ))) * (B ^ r * Q + B ^ (2 * r) * Real.sqrt Q) := fun T hT => by
    have hTsub : T ⊆ S := Finset.mem_powerset.mp hT; set δ := ∑ P ∈ T, P.natDegree; have hδ_le : δ ≤ M.natDegree := (by rw [← natDegree_prod_factors_eq hMm hMsf]; exact Finset.sum_le_sum_of_subset hTsub); have hsub_fib : (tuples.filter fun b => matchSet b = T).card ≤ (tuples.filter fun b => ∀ P ∈ T, ∃ τ ∈ fpfInvolutions r, ∀ j, P ∣ b (τ j) - b j).card := Finset.card_le_card fun b hb => by rcases Finset.mem_filter.mp hb with ⟨hbt, hmeq⟩; exact Finset.mem_filter.mpr ⟨hbt, fun P hPT => by have hPm : P ∈ matchSet b := hmeq.symm ▸ hPT; exact (Finset.mem_filter.mp hPm).2⟩
    have hfc : ((tuples.filter fun b => matchSet b = T).card : ℝ) ≤ ((AllMod3Lagrange.doubleFactorialOdd r : ℝ) ^ T.card) * (if δ ≤ m then q ^ (2 * r * m - r * δ) else B ^ r) := by
      have h1 : ((tuples.filter fun b => matchSet b = T).card : ℝ) ≤ ((AllMod3Lagrange.doubleFactorialOdd r : ℝ) ^ T.card) * ((if δ ≤ m then (Fintype.card Fq) ^ (2 * r * m - r * δ) else (Fintype.card Fq) ^ (r * m) : ℕ) : ℝ) := (by exact_mod_cast le_trans hsub_fib (matching_fiber_card_le hMm hMsf m r hTsub)); split_ifs at h1 ⊢ with hdm; · simpa [q] using h1
      · simpa [B, q, pow_mul, mul_comm] using h1
    have hprod_ST : ∏ P ∈ S \ T, (4 * r : ℝ) * Real.sqrt (q ^ P.natDegree) = (∏ _P ∈ S \ T, (4 * r : ℝ)) * Real.sqrt (q ^ (M.natDegree - δ)) := by
      rw [Finset.prod_mul_distrib]; congr 1; have hsq_prod : ∀ U : Finset Fq[X], ∏ P ∈ U, Real.sqrt (q ^ P.natDegree) = Real.sqrt (q ^ (∑ P ∈ U, P.natDegree)) := fun U => (by induction U using Finset.induction_on with | empty => simp | insert a t ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add, Real.sqrt_mul (by positivity), ih])
      rw [hsq_prod, show ∑ P ∈ S \ T, P.natDegree = M.natDegree - δ by have hsp := Finset.sum_sdiff hTsub (f := fun P : Fq[X] => P.natDegree); rw [natDegree_prod_factors_eq hMm hMsf] at hsp; omega]
    have hmain_part : (if δ ≤ m then q ^ (2 * r * m - r * δ) else B ^ r) * (q ^ δ * Real.sqrt (q ^ (M.natDegree - δ))) ≤ B ^ r * Q + B ^ (2 * r) * Real.sqrt Q := by
      split_ifs with hdm
      · have hq_split : q ^ δ * Real.sqrt (q ^ (M.natDegree - δ)) = Real.sqrt (q ^ δ) * Real.sqrt Q := by
          have h1 : Real.sqrt (q ^ δ) * Real.sqrt (q ^ δ) = q ^ δ := Real.mul_self_sqrt (by positivity); have h2' : Real.sqrt (q ^ δ) * Real.sqrt (q ^ (M.natDegree - δ)) = Real.sqrt Q := (by rw [← Real.sqrt_mul (by positivity), ← pow_add, Nat.add_sub_of_le hδ_le]); rw [← h2', ← mul_assoc, h1]
        have hsqrt_le : Real.sqrt (q ^ δ) ≤ q ^ (r * δ) := le_trans
          (by have := one_le_pow₀ hq1 (n := δ); nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ q ^ δ), Real.sqrt_nonneg (q ^ δ)])
          (pow_le_pow_right₀ hq1 (Nat.le_mul_of_pos_left δ hr))
        have hmul_le : q ^ (2 * r * m - r * δ) * Real.sqrt (q ^ δ) ≤ B ^ (2 * r) := by
          calc q ^ (2 * r * m - r * δ) * Real.sqrt (q ^ δ) ≤ q ^ (2 * r * m - r * δ) * q ^ (r * δ) := mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
            _ = q ^ (2 * r * m - r * δ + r * δ) := (pow_add q _ _).symm
            _ = B ^ (2 * r) := by have h2rm : 2 * r * m = r * m + r * m := (by ring); have hle : r * δ ≤ 2 * r * m := (by have := Nat.mul_le_mul_left r hdm; omega); rw [Nat.sub_add_cancel hle, show B ^ (2 * r) = q ^ (2 * r * m) by dsimp only [B]; rw [← pow_mul, mul_comm]]
        rw [hq_split, ← mul_assoc]; linarith [mul_le_mul_of_nonneg_right hmul_le (Real.sqrt_nonneg Q), show (0 : ℝ) ≤ B ^ r * Q by positivity]
      · have hsq : Real.sqrt (q ^ (M.natDegree - δ)) ≤ q ^ (M.natDegree - δ) := by
          have := one_le_pow₀ hq1 (n := M.natDegree - δ); nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ q ^ (M.natDegree - δ)), Real.sqrt_nonneg (q ^ (M.natDegree - δ))]
        have hq_le_Q : q ^ δ * Real.sqrt (q ^ (M.natDegree - δ)) ≤ Q := by
          calc q ^ δ * Real.sqrt (q ^ (M.natDegree - δ)) ≤ q ^ δ * q ^ (M.natDegree - δ) := mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = Q := by rw [← pow_add, Nat.add_sub_of_le hδ_le]
        linarith [mul_le_mul_of_nonneg_left hq_le_Q (by positivity : (0 : ℝ) ≤ B ^ r), show (0 : ℝ) ≤ B ^ (2 * r) * Real.sqrt Q by positivity]
    rw [Finset.prod_pow_eq_pow_sum, hprod_ST]
    calc ((tuples.filter fun b => matchSet b = T).card : ℝ) * (q ^ δ * ((∏ _P ∈ S \ T, (4 * r : ℝ)) * Real.sqrt (q ^ (M.natDegree - δ))))
        ≤ ((AllMod3Lagrange.doubleFactorialOdd r : ℝ) ^ T.card * (if δ ≤ m then q ^ (2 * r * m - r * δ) else B ^ r)) * (q ^ δ * ((∏ _P ∈ S \ T, (4 * r : ℝ)) * Real.sqrt (q ^ (M.natDegree - δ)))) := mul_le_mul_of_nonneg_right hfc (by positivity)
      _ = ((∏ _P ∈ T, (AllMod3Lagrange.doubleFactorialOdd r : ℝ)) * (∏ _P ∈ S \ T, (4 * r : ℝ))) * ((if δ ≤ m then q ^ (2 * r * m - r * δ) else B ^ r) * (q ^ δ * Real.sqrt (q ^ (M.natDegree - δ)))) := by simp only [Finset.prod_const]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmain_part (by positivity)
  calc W2rFq M m r ≤ ∑ b ∈ tuples, |((∑ x ∈ polyDegLTFinsetFq Fq M.natDegree, ∏ j : Fin (2 * r), quadPolyChar (x + b j) M : ℤ) : ℝ)| := by rw [hexpand]; exact Finset.sum_le_sum fun b _ => le_abs_self _
    _ ≤ ∑ b ∈ tuples, (∏ P ∈ matchSet b, q ^ P.natDegree) * (∏ P ∈ S \ matchSet b, (4 * r : ℝ) * Real.sqrt (q ^ P.natDegree)) := Finset.sum_le_sum fun b _ => local_prod_matched_unmatched_le h2 hMm hMsf hr b
    _ = ∑ T ∈ S.powerset, ((tuples.filter fun b => matchSet b = T).card : ℝ) * ((∏ P ∈ T, q ^ P.natDegree) * (∏ P ∈ S \ T, (4 * r : ℝ) * Real.sqrt (q ^ P.natDegree))) := by
        rw [← Finset.sum_fiberwise_of_maps_to (t := S.powerset) (g := matchSet) (fun b _ => Finset.mem_powerset.mpr (Finset.filter_subset _ _))]
        refine Finset.sum_congr rfl fun T _ => by
          rw [show ∑ b ∈ tuples.filter (fun b => matchSet b = T), (∏ P ∈ matchSet b, q ^ P.natDegree) * (∏ P ∈ S \ matchSet b, (4 * r : ℝ) * Real.sqrt (q ^ P.natDegree)) = ∑ _b ∈ tuples.filter (fun b => matchSet b = T), (∏ P ∈ T, q ^ P.natDegree) * (∏ P ∈ S \ T, (4 * r : ℝ) * Real.sqrt (q ^ P.natDegree)) from Finset.sum_congr rfl fun b hb => by rw [(Finset.mem_filter.mp hb).2]]; simp
    _ ≤ (∑ T ∈ S.powerset, (∏ _P ∈ T, (AllMod3Lagrange.doubleFactorialOdd r : ℝ)) * (∏ _P ∈ S \ T, (4 * r : ℝ))) * (B ^ r * Q + B ^ (2 * r) * Real.sqrt Q) := by rw [Finset.sum_mul]; exact Finset.sum_le_sum hterm
    _ ≤ C_r ^ S.card * (B ^ r * Q + B ^ (2 * r) * Real.sqrt Q) := mul_le_mul_of_nonneg_right (AllMod3Lagrange.composite_euler_sum_le S _ _ C_r (by positivity) (fun _ _ => ⟨by positivity, by positivity⟩) (fun _ _ => le_rfl)) (by positivity)
/-- **Bridge `B2` Headline Theorem (`F_3[T]`)**: Unconditional composite `2r`-th moment bound for `Part1.jacobiF3` modulo any monic squarefree `M : F3Poly`. -/
theorem composite_W2r_bound {M : F3Poly} (hMm : M.Monic) (hMsf : Squarefree M) (m : ℕ) {r : ℕ} (hr : 1 ≤ r) : let Q : ℝ := (3 : ℝ) ^ M.natDegree; let B : ℝ := (3 : ℝ) ^ m
    let C_r : ℝ := (AllMod3Lagrange.doubleFactorialOdd r : ℝ) + (4 * r : ℝ)
    ∑ x ∈ AllMod3Lagrange.polyDegLTFinset M.natDegree, (∑ b ∈ AllMod3Lagrange.polyDegLTFinset m, (jacobiF3 (x + b) M : ℝ)) ^ (2 * r) ≤ C_r ^ (normalizedFactors M).toFinset.card * (B ^ r * Q + B ^ (2 * r) * Real.sqrt Q) := by
  have h := composite_W2r_bound_gen (Fq := ZMod 3) (by decide : (2 : ZMod 3) ≠ 0) hMm hMsf m hr; simpa only [W2rFq, ZMod.card, Nat.cast_ofNat, polyDegLTFinsetFq_eq_F3, ← jacobiF3_eq_quadPolyChar hMm] using h
end BridgeB2
/-! ## Section 3: Bridge `B3` (Ultrametric Zero-Boundary Shift, Energy, 3-Factor Hölder & Unconditional Burgess) -/
section BridgeB3
lemma holder_three_factor {ι : Type*} (I : Finset ι) (f g : ι → ℝ) (hf : ∀ y ∈ I, 0 ≤ f y) (hg : ∀ y ∈ I, 0 ≤ g y) {r : ℕ} (hr : 1 ≤ r) : (∑ y ∈ I, f y * g y) ^ (2 * r) ≤ (∑ y ∈ I, f y) ^ (2 * r - 2) * (∑ y ∈ I, (f y) ^ 2) * (∑ y ∈ I, (g y) ^ (2 * r)) := by
  set S1 := ∑ y ∈ I, f y; set S2 := ∑ y ∈ I, (f y) ^ 2; set S3 := ∑ y ∈ I, (g y) ^ (2 * r); have hS1 : 0 ≤ S1 := Finset.sum_nonneg hf; have hS2 : 0 ≤ S2 := Finset.sum_nonneg fun y _ => sq_nonneg (f y); have hS3 : 0 ≤ S3 := Finset.sum_nonneg fun y hy => pow_nonneg (hg y hy) (2 * r); by_cases h0 : S1 = 0 ∨ S2 = 0 ∨ S3 = 0
  · have hzero : ∀ y ∈ I, f y * g y = 0 := fun y hy => by
      rcases h0 with h1 | h2 | h3; · rw [(Finset.sum_eq_zero_iff_of_nonneg hf).mp h1 y hy, zero_mul]
      · have := (Finset.sum_eq_zero_iff_of_nonneg fun z _ => sq_nonneg (f z)).mp h2 y hy; rw [sq_eq_zero_iff.mp this, zero_mul]
      · have := (Finset.sum_eq_zero_iff_of_nonneg fun z hz => pow_nonneg (hg z hz) (2 * r)).mp h3 y hy; rw [(pow_eq_zero_iff (by omega : 2 * r ≠ 0)).mp this, mul_zero]
    rw [Finset.sum_eq_zero hzero, zero_pow (by omega : 2 * r ≠ 0)]; positivity
  · push Not at h0; rcases h0 with ⟨hS1ne, hS2ne, hS3ne⟩; have hS1p : 0 < S1 := lt_of_le_of_ne hS1 (Ne.symm hS1ne); have hS2p : 0 < S2 := lt_of_le_of_ne hS2 (Ne.symm hS2ne); have hS3p : 0 < S3 := lt_of_le_of_ne hS3 (Ne.symm hS3ne); have hrp : (0 : ℝ) < r := (by exact_mod_cast hr); let w1 : ℝ := ((r : ℝ) - 1) / r; let w2 : ℝ := 1 / (2 * r); let w3 : ℝ := 1 / (2 * r); have hr1 : (1 : ℝ) ≤ r := (by exact_mod_cast hr); have hw1 : 0 ≤ w1 := div_nonneg (by linarith) (le_of_lt hrp); have hw2 : 0 ≤ w2 := (by positivity); have hw3 : 0 ≤ w3 := (by positivity)
    have hwsum : w1 + w2 + w3 = 1 := (by dsimp only [w1, w2, w3]; field_simp [ne_of_gt hrp]; ring); set D := S1 ^ w1 * S2 ^ w2 * S3 ^ w3; have hDp : 0 < D := (by positivity)
    have hpt : ∀ y ∈ I, f y * g y / D ≤ w1 * (f y / S1) + w2 * ((f y) ^ 2 / S2) + w3 * ((g y) ^ (2 * r) / S3) := fun y hy => by
      have hfy := hf y hy; have hgy := hg y hy
      have ham := Real.geom_mean_le_arith_mean3_weighted hw1 hw2 hw3
        (div_nonneg hfy (le_of_lt hS1p)) (div_nonneg (sq_nonneg (f y)) (le_of_lt hS2p))
        (div_nonneg (pow_nonneg hgy (2 * r)) (le_of_lt hS3p)) hwsum
      have hlhs : (f y / S1) ^ w1 * ((f y) ^ 2 / S2) ^ w2 * ((g y) ^ (2 * r) / S3) ^ w3 = f y * g y / D := by
        rw [Real.div_rpow hfy (le_of_lt hS1p), Real.div_rpow (sq_nonneg _) (le_of_lt hS2p), Real.div_rpow (pow_nonneg hgy _) (le_of_lt hS3p)]; have h1 : ((f y) ^ 2) ^ w2 = (f y) ^ (2 * w2) := (by rw [← Real.rpow_natCast (f y) 2, ← Real.rpow_mul hfy]; norm_num); have h2 : ((g y) ^ (2 * r)) ^ w3 = g y := (by rw [← Real.rpow_natCast (g y) (2 * r), ← Real.rpow_mul hgy, show ((2 * r : ℕ) : ℝ) * w3 = 1 by dsimp only [w3]; push_cast; field_simp [ne_of_gt hrp], Real.rpow_one])
        have h3 : (f y) ^ w1 * (f y) ^ (2 * w2) = f y := by
          by_cases hfy0 : f y = 0; · rw [hfy0, mul_comm, Real.zero_rpow (by dsimp only [w2]; positivity), zero_mul]
          · rw [← Real.rpow_add (lt_of_le_of_ne hfy (Ne.symm hfy0)), show w1 + 2 * w2 = 1 by dsimp only [w1, w2]; field_simp [ne_of_gt hrp]; ring, Real.rpow_one]
        rw [h1, h2]; dsimp only [D]; field_simp [ne_of_gt hS1p, ne_of_gt hS2p, ne_of_gt hS3p]; rw [h3, mul_comm]
      rwa [hlhs] at ham
    have hsum_le : (∑ y ∈ I, f y * g y) / D ≤ 1 := by
      rw [Finset.sum_div]
      calc ∑ y ∈ I, f y * g y / D
          ≤ ∑ y ∈ I, (w1 * (f y / S1) + w2 * ((f y) ^ 2 / S2) + w3 * ((g y) ^ (2 * r) / S3)) := Finset.sum_le_sum hpt
        _ = w1 * (S1 / S1) + w2 * (S2 / S2) + w3 * (S3 / S3) := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, S1, S2, S3]
        _ = 1 := by rw [div_self hS1ne, div_self hS2ne, div_self hS3ne]; linarith
    have hfg_le : ∑ y ∈ I, f y * g y ≤ D := (div_le_one hDp).mp hsum_le
    have hDpow : D ^ (2 * r) = S1 ^ (2 * r - 2) * S2 * S3 := by
      dsimp only [D]; rw [mul_pow, mul_pow, ← Real.rpow_natCast (S1 ^ w1), ← Real.rpow_natCast (S2 ^ w2), ← Real.rpow_natCast (S3 ^ w3), ← Real.rpow_mul hS1, ← Real.rpow_mul hS2, ← Real.rpow_mul hS3]; have he1 : w1 * ((2 * r : ℕ) : ℝ) = ((2 * r - 2 : ℕ) : ℝ) := (by rw [Nat.cast_sub (by omega : 2 ≤ 2 * r)]; dsimp only [w1]; push_cast; field_simp [ne_of_gt hrp]); have he2 : w2 * ((2 * r : ℕ) : ℝ) = 1 := (by dsimp only [w2]; push_cast; field_simp [ne_of_gt hrp]); rw [he1, he2, Real.rpow_natCast, Real.rpow_one, Real.rpow_one]
    rw [← hDpow]; exact pow_le_pow_left₀ (Finset.sum_nonneg fun y hy => mul_nonneg (hf y hy) (hg y hy)) hfg_le (2 * r)
lemma ultrametric_shift_sum_eq {Fq : Type*} [Field Fq] [Fintype Fq] {dA h m0 : ℕ} (hle : dA + h ≤ m0) {a u : Fq[X]} (ha : a ∈ monicsFinsetFq Fq dA) (hu : u ∈ polyDegLTFinsetFq Fq h) (φ : Fq[X] → ℤ) : ∑ v ∈ monicsFinsetFq Fq m0, φ v = ∑ v ∈ monicsFinsetFq Fq m0, φ (v + a * u) := by
  rcases mem_monicsFinsetFq.mp ha with ⟨ham, had⟩
  have hau_lt : (a * u).degree < (m0 : WithBot ℕ) := by
    by_cases hu0 : u = 0; · simp [hu0]
    have hu_lt := mem_polyDegLTFinsetFq.mp hu; rw [Polynomial.degree_eq_natDegree hu0] at hu_lt; have : u.natDegree < h := WithBot.coe_lt_coe.mp hu_lt; rw [Polynomial.degree_eq_natDegree (mul_ne_zero ham.ne_zero hu0), Polynomial.natDegree_mul ham.ne_zero hu0, had]; have hnat : dA + u.natDegree < m0 := (by omega); exact WithBot.coe_lt_coe.mpr hnat
  have hshift_mem : ∀ v ∈ monicsFinsetFq Fq m0, v + a * u ∈ monicsFinsetFq Fq m0 := fun v hv => (by rcases mem_monicsFinsetFq.mp hv with ⟨hvm, hvd⟩; have hlt : (a * u).degree < v.degree := (by rw [degree_eq_natDegree hvm.ne_zero, hvd]; exact hau_lt); exact mem_monicsFinsetFq.mpr ⟨hvm.add_of_left hlt, by rw [natDegree_add_eq_left_of_degree_lt hlt, hvd]⟩)
  have hshift_sub : ∀ v ∈ monicsFinsetFq Fq m0, v - a * u ∈ monicsFinsetFq Fq m0 := fun v hv => (by rcases mem_monicsFinsetFq.mp hv with ⟨hvm, hvd⟩; have hlt : (-(a * u)).degree < v.degree := (by rw [degree_neg, degree_eq_natDegree hvm.ne_zero, hvd]; exact hau_lt); rw [sub_eq_add_neg]; exact mem_monicsFinsetFq.mpr ⟨hvm.add_of_left hlt, by rw [natDegree_add_eq_left_of_degree_lt hlt, hvd]⟩); exact (Finset.sum_bij (fun v _ => v + a * u) hshift_mem (fun _ _ _ _ heq => add_right_cancel heq) (fun w hw => ⟨w - a * u, hshift_sub w hw, by ring⟩) (fun _ _ => rfl)).symm
/-- Generic residue multiplicities `ν(y) = #{(a, v) ∈ A × V : M ∣ v + Γ - a * y}`. -/
def nuCountFq {Fq : Type*} [Field Fq] [DecidableEq Fq] (M Γ : Fq[X]) (A V : Finset Fq[X]) (y : Fq[X]) : ℕ := ((A ×ˢ V).filter fun p => M ∣ (p.2 + Γ - p.1 * y)).card
lemma nuCountFq_eq_F3 (M Γ : F3Poly) (A V : Finset F3Poly) (y : F3Poly) : nuCountFq M Γ A V y = AllMod3Lagrange.nuCount M Γ A V y := by unfold nuCountFq AllMod3Lagrange.nuCount; congr 1
lemma exists_unique_residue_mod {Fq : Type*} [Field Fq] [Fintype Fq] {M : Fq[X]} {D : ℕ} (hMm : M.Monic) (hMd : M.natDegree = D) {a z : Fq[X]} (hcop : IsCoprime a M) : ∃! y ∈ polyDegLTFinsetFq Fq D, M ∣ (z - a * y) := by
  rcases hcop with ⟨u, v, huv⟩; let y0 : Fq[X] := (z * u) %ₘ M; have hy0_lt : y0.degree < (D : WithBot ℕ) := (by rw [← hMd, ← Polynomial.degree_eq_natDegree hMm.ne_zero]; exact Polynomial.degree_modByMonic_lt _ hMm)
  have hy0_dvd : M ∣ (z - a * y0) := by
    have hmod := Polynomial.modByMonic_add_div (z * u) M; refine ⟨z * v + a * ((z * u) /ₘ M), ?_⟩; have h1 : z = z * (u * a + v * M) := (by rw [huv, mul_one])
    have h2 : a * (z * u) = a * y0 + M * (a * ((z * u) /ₘ M)) := by
      calc a * (z * u) = a * (y0 + M * ((z * u) /ₘ M)) := by rw [hmod]
        _ = a * y0 + M * (a * ((z * u) /ₘ M)) := by ring
    calc z - a * y0 = z * (u * a + v * M) - a * y0 := by rw [← h1]
      _ = a * (z * u) - a * y0 + M * (z * v) := by ring
      _ = M * (z * v + a * ((z * u) /ₘ M)) := by rw [h2]; ring
  refine ⟨y0, ⟨mem_polyDegLTFinsetFq.mpr hy0_lt, hy0_dvd⟩, fun y ⟨hy_mem, hy_dvd⟩ => ?_⟩; have hcop' : IsCoprime a M := ⟨u, v, huv⟩
  have hM_dvd : M ∣ (y - y0) := hcop'.symm.dvd_of_dvd_mul_left
    (by simpa [mul_sub, sub_sub_sub_cancel_left] using dvd_sub hy0_dvd hy_dvd)
  have hlt : (y - y0).degree < (M.natDegree : WithBot ℕ) := (by rw [hMd]; exact lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt (mem_polyDegLTFinsetFq.mp hy_mem) hy0_lt)); by_contra hne; have h0 : y - y0 ≠ 0 := sub_ne_zero.mpr hne; have hle := Polynomial.natDegree_le_of_dvd hM_dvd h0; rw [Polynomial.degree_eq_natDegree h0] at hlt; have : (y - y0).natDegree < M.natDegree := WithBot.coe_lt_coe.mp hlt; omega
lemma sum_nuCountFq_eq {Fq : Type*} [Field Fq] [DecidableEq Fq] [Fintype Fq] {M Γ : Fq[X]} {D : ℕ} (hMm : M.Monic) (hMd : M.natDegree = D) {A V : Finset Fq[X]} (hA_copM : ∀ a ∈ A, IsCoprime a M) : ∑ y ∈ polyDegLTFinsetFq Fq D, nuCountFq M Γ A V y = A.card * V.card := by
  have huniq : ∀ p ∈ A ×ˢ V, ∃! y ∈ polyDegLTFinsetFq Fq D, M ∣ (p.2 + Γ - p.1 * y) := fun p hp => exists_unique_residue_mod hMm hMd (hA_copM p.1 (Finset.mem_product.mp hp).1)
  have hdisj : (polyDegLTFinsetFq Fq D : Set Fq[X]).PairwiseDisjoint
      (fun y => (A ×ˢ V).filter fun p => M ∣ (p.2 + Γ - p.1 * y)) := fun y1 hy1 y2 hy2 hne =>
    Finset.disjoint_left.mpr fun p h1 h2 => hne (by
      obtain ⟨_, _, hu⟩ := huniq p (Finset.mem_filter.mp h1).1
      exact (hu y1 ⟨hy1, (Finset.mem_filter.mp h1).2⟩).trans (hu y2 ⟨hy2, (Finset.mem_filter.mp h2).2⟩).symm)
  unfold nuCountFq
  rw [← Finset.card_biUnion hdisj, show ((polyDegLTFinsetFq Fq D).biUnion fun y =>
      (A ×ˢ V).filter fun p => M ∣ (p.2 + Γ - p.1 * y)) = A ×ˢ V by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_filter]; constructor; · rintro ⟨_, _, hp, _⟩; exact hp
    · intro hp; obtain ⟨y, ⟨hy, hdvd⟩, _⟩ := huniq p hp; exact ⟨y, hy, hp, hdvd⟩, Finset.card_product]
lemma sum_nuCountFq_sq_le_twice {Fq : Type*} [Field Fq] [DecidableEq Fq] [Fintype Fq] {M Γ : Fq[X]} {D m0 dA : ℕ} (hMm : M.Monic) (hMd : M.natDegree = D) (hdA : dA ≤ m0) (hsum : dA + m0 ≤ D) {A : Finset Fq[X]} (hA_sub : A ⊆ monicsFinsetFq Fq dA) (hA_copM : ∀ a ∈ A, IsCoprime a M) (hA_cop : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → IsCoprime a a') : ∑ y ∈ polyDegLTFinsetFq Fq D, (nuCountFq M Γ A (monicsFinsetFq Fq m0) y) ^ 2 ≤ 2 * A.card * (monicsFinsetFq Fq m0).card := by
  let V := monicsFinsetFq Fq m0; let E := ((A ×ˢ V) ×ˢ (A ×ˢ V)).filter fun p => M ∣ (p.2.1 * (p.1.2 + Γ) - p.1.1 * (p.2.2 + Γ))
  have hdeg_sub : ∀ {d : ℕ} {f g : Fq[X]}, f ∈ monicsFinsetFq Fq d → g ∈ monicsFinsetFq Fq d → (f - g).degree < (d : WithBot ℕ) := by
    intro d f g hf hg; rcases mem_monicsFinsetFq.mp hf with ⟨hfm, hfd⟩; rcases mem_monicsFinsetFq.mp hg with ⟨hgm, hgd⟩; rw [Polynomial.degree_lt_iff_coeff_zero]; intro k hk; rw [coeff_sub]; by_cases hkd : k = d; · subst hkd; rw [show f.coeff k = 1 by rw [← hfd, hfm.coeff_natDegree], show g.coeff k = 1 by rw [← hgd, hgm.coeff_natDegree], sub_self]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sub_self]
  have heq0_dvd : ∀ {p : Fq[X]}, M ∣ p → p.degree < (M.natDegree : WithBot ℕ) → p = 0 := fun {p} hd hlt => (by by_contra hp0; have hle := Polynomial.natDegree_le_of_dvd hd hp0; rw [Polynomial.degree_eq_natDegree hp0] at hlt; have : p.natDegree < M.natDegree := WithBot.coe_lt_coe.mp hlt; omega); have huniq : ∀ p ∈ A ×ˢ V, ∃! y ∈ polyDegLTFinsetFq Fq D, M ∣ (p.2 + Γ - p.1 * y) := fun p hp => exists_unique_residue_mod hMm hMd (hA_copM p.1 (Finset.mem_product.mp hp).1)
  have hsum_eq_E : ∑ y ∈ polyDegLTFinsetFq Fq D, (nuCountFq M Γ A V y) ^ 2 = E.card := by
    have hsq : ∀ y ∈ polyDegLTFinsetFq Fq D, (nuCountFq M Γ A V y) ^ 2 = (((A ×ˢ V) ×ˢ (A ×ˢ V)).filter fun q => M ∣ (q.1.2 + Γ - q.1.1 * y) ∧ M ∣ (q.2.2 + Γ - q.2.1 * y)).card := fun y _ => (by unfold nuCountFq; rw [sq, ← Finset.card_product]; congr 1; ext ⟨p1, p2⟩; simp [and_assoc, and_left_comm]); rw [Finset.sum_congr rfl hsq, ← Finset.card_biUnion]
    · congr 1; ext ⟨⟨a, F0⟩, ⟨a', F0'⟩⟩; simp only [E, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product]; constructor
      · rintro ⟨y, _, ⟨⟨⟨ha, hF0⟩, ⟨ha', hF0'⟩⟩, h1, h2⟩⟩; exact ⟨⟨⟨ha, hF0⟩, ⟨ha', hF0'⟩⟩, by simpa [mul_sub, mul_left_comm] using dvd_sub (dvd_mul_of_dvd_right h1 a') (dvd_mul_of_dvd_right h2 a)⟩
      · rintro ⟨⟨⟨ha, hF0⟩, ⟨ha', hF0'⟩⟩, hcol⟩; obtain ⟨y, ⟨hy_mem, hy1⟩, _⟩ := huniq (a, F0) (Finset.mem_product.mpr ⟨ha, hF0⟩); exact ⟨y, hy_mem, ⟨⟨⟨ha, hF0⟩, ⟨ha', hF0'⟩⟩, hy1, (hA_copM a ha).symm.dvd_of_dvd_mul_left (by simpa [mul_sub, mul_left_comm] using dvd_sub (dvd_mul_of_dvd_right hy1 a') hcol)⟩⟩
    · intro y1 hy1 y2 hy2 hne; exact Finset.disjoint_left.mpr fun ⟨p1, _⟩ h1 h2 => hne (by
        obtain ⟨_, _, hu⟩ := huniq p1 (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
        exact (hu y1 ⟨hy1, (Finset.mem_filter.mp h1).2.1⟩).trans (hu y2 ⟨hy2, (Finset.mem_filter.mp h2).2.1⟩).symm)
  rw [hsum_eq_E]; let Ediag := E.filter fun p => p.1.1 = p.2.1; let Eoff := E.filter fun p => p.1.1 ≠ p.2.1
  have hsplit : E.card = Ediag.card + Eoff.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext p; simp only [Ediag, Eoff, Finset.mem_union, Finset.mem_filter]; tauto
    · exact Finset.disjoint_left.mpr fun p h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hdiag : Ediag.card ≤ A.card * V.card := by
    have hsub : Ediag ⊆ (A ×ˢ V).image fun p => (p, p) := fun ⟨⟨a, F0⟩, ⟨a', F0'⟩⟩ hp => by
      simp only [Ediag, E, Finset.mem_filter, Finset.mem_product] at hp; rcases hp with ⟨⟨⟨⟨ha, hF0⟩, ⟨_, hF0'⟩⟩, hcol⟩, rfl⟩; have hMdvd : M ∣ (F0 - F0') := (hA_copM a ha).symm.dvd_of_dvd_mul_left (by simpa [mul_sub, mul_add, sub_sub_sub_cancel_right] using hcol); have hm0D : m0 ≤ D := (by omega); have hlt : (F0 - F0').degree < (M.natDegree : WithBot ℕ) := (by rw [hMd]; exact lt_of_lt_of_le (hdeg_sub hF0 hF0') (WithBot.coe_le_coe.mpr hm0D)); have heq : F0 = F0' := sub_eq_zero.mp (heq0_dvd hMdvd hlt); subst heq
      exact Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨ha, hF0⟩)
    exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (Finset.card_product A V).le)
  have hoff_fib : ∀ {a a' : Fq[X]}, a ∈ monicsFinsetFq Fq dA → a' ∈ monicsFinsetFq Fq dA → IsCoprime a a' → ((V ×ˢ V).filter fun q => M ∣ (a' * (q.1 + Γ) - a * (q.2 + Γ))).card ≤ (Fintype.card Fq) ^ (m0 - dA) := fun {a a'} ha ha' hcop => by
    let S := (V ×ˢ V).filter fun q => M ∣ (a' * (q.1 + Γ) - a * (q.2 + Γ)); by_cases hneS : S.Nonempty
    · obtain ⟨⟨G0, G0'⟩, hGmem⟩ := hneS; have hG := Finset.mem_filter.mp hGmem; rcases Finset.mem_product.mp hG.1 with ⟨hG0, hG0'⟩; rcases mem_monicsFinsetFq.mp ha with ⟨ham, had⟩; have hmul_mon : ∀ x ∈ monicsFinsetFq Fq dA, ∀ y ∈ V, x * y ∈ monicsFinsetFq Fq (dA + m0) := fun x hx y hy => (by rcases mem_monicsFinsetFq.mp hx with ⟨hxm, hxd⟩; rcases mem_monicsFinsetFq.mp hy with ⟨hym, hyd⟩; exact mem_monicsFinsetFq.mpr ⟨hxm.mul hym, by rw [Polynomial.natDegree_mul hxm.ne_zero hym.ne_zero, hxd, hyd]⟩)
      have hsub : S ⊆ (polyDegLTFinsetFq Fq (m0 - dA)).image fun Δ => (G0 + a * Δ, G0' + a' * Δ) := fun ⟨F0, F0'⟩ hFmem => by
        have hF := Finset.mem_filter.mp hFmem; rcases Finset.mem_product.mp hF.1 with ⟨hF0, hF0'⟩; have hdiff_dvd : M ∣ ((a' * F0 - a * F0') - (a' * G0 - a * G0')) := (by rw [show (a' * F0 - a * F0') - (a' * G0 - a * G0') = (a' * (F0 + Γ) - a * (F0' + Γ)) - (a' * (G0 + Γ) - a * (G0' + Γ)) by ring]; exact dvd_sub hF.2 hG.2)
        have hlt_all : ((a' * F0 - a * F0') - (a' * G0 - a * G0')).degree < (M.natDegree : WithBot ℕ) := (by rw [hMd]; exact lt_of_lt_of_le (lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt (hdeg_sub (hmul_mon a' ha' F0 hF0) (hmul_mon a ha F0' hF0')) (hdeg_sub (hmul_mon a' ha' G0 hG0) (hmul_mon a ha G0' hG0')))) (WithBot.coe_le_coe.mpr hsum)); have heq_lin : a' * (F0 - G0) = a * (F0' - G0') := (by linear_combination sub_eq_zero.mp (heq0_dvd hdiff_dvd hlt_all)); rcases hcop.dvd_of_dvd_mul_left ⟨F0' - G0', heq_lin⟩ with ⟨Δ, hΔ⟩
        have hΔ' : F0' - G0' = a' * Δ := mul_left_cancel₀ ham.ne_zero (by rw [← heq_lin, hΔ]; ring)
        have hΔ_lt : Δ.degree < ((m0 - dA : ℕ) : WithBot ℕ) := by
          by_cases hΔ0 : Δ = 0; · simp [hΔ0]
          have hFG := hdeg_sub hF0 hG0; rw [hΔ, Polynomial.degree_eq_natDegree (mul_ne_zero ham.ne_zero hΔ0), Polynomial.natDegree_mul ham.ne_zero hΔ0, had] at hFG; have : dA + Δ.natDegree < m0 := WithBot.coe_lt_coe.mp hFG; have hsub_lt : Δ.natDegree < m0 - dA := (by omega); rw [Polynomial.degree_eq_natDegree hΔ0]; exact WithBot.coe_lt_coe.mpr hsub_lt
        exact Finset.mem_image.mpr ⟨Δ, mem_polyDegLTFinsetFq.mpr hΔ_lt, by ext <;> simp [← hΔ, ← hΔ']⟩
      exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (card_polyDegLTFinsetFq Fq (m0 - dA)).le)
    · change S.card ≤ _; rw [Finset.not_nonempty_iff_eq_empty.mp hneS, Finset.card_empty]; exact Nat.zero_le _
  let pairSet := (A ×ˢ A).filter fun p => p.1 ≠ p.2
  have hEq_biUnion : Eoff = pairSet.biUnion fun p =>
      ((V ×ˢ V).filter fun q => M ∣ (p.2 * (q.1 + Γ) - p.1 * (q.2 + Γ))).image fun q => ((p.1, q.1), (p.2, q.2)) := by
    ext ⟨⟨a, F0⟩, ⟨a', F0'⟩⟩; simp only [Eoff, E, pairSet, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_product]; constructor; · rintro ⟨⟨⟨⟨ha, hF0⟩, ⟨ha', hF0'⟩⟩, hcol⟩, hne⟩; exact ⟨(a, a'), ⟨⟨ha, ha'⟩, hne⟩, (F0, F0'), ⟨⟨hF0, hF0'⟩, hcol⟩, rfl⟩
    · rintro ⟨⟨a1, a2⟩, ⟨⟨ha1, ha2⟩, hne⟩, ⟨f1, f2⟩, ⟨⟨hf1, hf2⟩, hcol⟩, hmk⟩; rcases Prod.mk.inj hmk with ⟨h1, h2⟩; rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; exact ⟨⟨⟨⟨ha1, hf1⟩, ⟨ha2, hf2⟩⟩, hcol⟩, hne⟩
  have hoff : Eoff.card ≤ A.card * V.card := by
    have hA_le : A.card ≤ (Fintype.card Fq) ^ dA := (by simpa [card_monicsFinsetFq] using Finset.card_le_card hA_sub)
    calc Eoff.card ≤ ∑ p ∈ pairSet, (((V ×ˢ V).filter fun q => M ∣ (p.2 * (q.1 + Γ) - p.1 * (q.2 + Γ))).image fun q => ((p.1, q.1), (p.2, q.2))).card := by rw [hEq_biUnion]; exact Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ pairSet, (Fintype.card Fq) ^ (m0 - dA) := Finset.sum_le_sum fun ⟨a, a'⟩ hp => by
          rcases Finset.mem_filter.mp hp with ⟨hprod, hne⟩; rcases Finset.mem_product.mp hprod with ⟨ha, ha'⟩; exact le_trans Finset.card_image_le (hoff_fib (hA_sub ha) (hA_sub ha') (hA_cop a ha a' ha' hne))
      _ ≤ A.card * A.card * (Fintype.card Fq) ^ (m0 - dA) := by rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_product]))
      _ ≤ A.card * ((Fintype.card Fq) ^ dA * (Fintype.card Fq) ^ (m0 - dA)) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hA_le)
      _ = A.card * V.card := by rw [← pow_add, Nat.add_sub_of_le hdA, card_monicsFinsetFq]
  rw [hsplit, two_mul, add_mul]; exact Nat.add_le_add hdiag hoff
/-- Core Burgess amplification inequality (explicit `A`) combining ultrametric shift, zero-log-loss energy, 3-factor Hölder, and Bridge `B2` `composite_W2r_bound_gen`. -/
theorem burgess_core_Fq {Fq : Type*} [Field Fq] [DecidableEq Fq] [Fintype Fq] (h2 : (2 : Fq) ≠ 0) {M Γ : Fq[X]} {D m0 dA h r : ℕ} (hMm : M.Monic) (hMsf : Squarefree M) (hMd : M.natDegree = D) (hr : 1 ≤ r) (hdAh : dA + h ≤ m0) (hsum : dA + m0 ≤ D) {A : Finset Fq[X]} (hA_sub : A ⊆ monicsFinsetFq Fq dA) (hA_copM : ∀ a ∈ A, IsCoprime a M) (hA_cop : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → IsCoprime a a') : let q : ℝ := Fintype.card Fq; let Q : ℝ := q ^ D; let Vc : ℝ := q ^ m0; let B : ℝ := q ^ h
    let C_r : ℝ := (AllMod3Lagrange.doubleFactorialOdd r : ℝ) + (4 * r : ℝ)
    (|(∑ v ∈ monicsFinsetFq Fq m0, (quadPolyChar (v + Γ) M : ℝ))| * (A.card : ℝ) * B) ^ (2 * r) ≤ ((A.card : ℝ) * Vc) ^ (2 * r - 2) * (2 * (A.card : ℝ) * Vc) * (C_r ^ (normalizedFactors M).toFinset.card * (B ^ r * Q + B ^ (2 * r) * Real.sqrt Q)) := by
  intro q Q Vc B C_r; let V := monicsFinsetFq Fq m0; let H := polyDegLTFinsetFq Fq h; let Y := polyDegLTFinsetFq Fq D; set S : ℤ := ∑ v ∈ V, quadPolyChar (v + Γ) M
  have hshift : (A.card : ℤ) * (H.card : ℤ) * S = ∑ a ∈ A, ∑ v ∈ V, ∑ u ∈ H, quadPolyChar (v + a * u + Γ) M := by
    have hinner : ∀ a ∈ A, ∀ u ∈ H, ∑ v ∈ V, quadPolyChar (v + a * u + Γ) M = S := fun a ha u hu => (ultrametric_shift_sum_eq hdAh (hA_sub ha) hu (fun x => quadPolyChar (x + Γ) M)).symm
    calc (A.card : ℤ) * (H.card : ℤ) * S = ∑ _a ∈ A, ∑ _u ∈ H, S := by simp [mul_assoc]
      _ = ∑ a ∈ A, ∑ u ∈ H, ∑ v ∈ V, quadPolyChar (v + a * u + Γ) M := Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun u hu => (hinner a ha u hu).symm
      _ = ∑ a ∈ A, ∑ v ∈ V, ∑ u ∈ H, quadPolyChar (v + a * u + Γ) M := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have huniq : ∀ p ∈ A ×ˢ V, ∃! y ∈ Y, M ∣ (p.2 + Γ - p.1 * y) := fun p hp => exists_unique_residue_mod hMm hMd (hA_copM p.1 (Finset.mem_product.mp hp).1); let yOf : Fq[X] × Fq[X] → Fq[X] := fun p => if hp : p ∈ A ×ˢ V then Classical.choose (huniq p hp) else 0; have hyOf : ∀ p ∈ A ×ˢ V, yOf p ∈ Y ∧ M ∣ (p.2 + Γ - p.1 * yOf p) := fun p hp => (by simp only [yOf, hp, ↓reduceDIte]; exact (Classical.choose_spec (huniq p hp)).1)
  have habs_le : (|(S : ℝ)| * (A.card : ℝ) * B) ≤ ∑ y ∈ Y, (nuCountFq M Γ A V y : ℝ) * |∑ u ∈ H, (quadPolyChar (y + u) M : ℝ)| := by
    have hHcard : (H.card : ℝ) = B := (by dsimp only [H, B, q]; exact_mod_cast card_polyDegLTFinsetFq Fq h)
    have hS_r : |(S : ℝ)| * (A.card : ℝ) * B =
        |(∑ p ∈ A ×ˢ V, ∑ u ∈ H, (quadPolyChar (p.2 + p.1 * u + Γ) M : ℝ))| := by
      have h1 : ((A.card : ℤ) * (H.card : ℤ) * S : ℝ) = ∑ p ∈ A ×ˢ V, ∑ u ∈ H, (quadPolyChar (p.2 + p.1 * u + Γ) M : ℝ) := (by rw [Finset.sum_product]; exact_mod_cast hshift); rw [← h1]; push_cast; rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) A.card), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) H.card), hHcard]; ring
    rw [hS_r]
    have hterm_abs : ∀ p ∈ A ×ˢ V,
        |∑ u ∈ H, (quadPolyChar (p.2 + p.1 * u + Γ) M : ℝ)| = |∑ u ∈ H, (quadPolyChar (yOf p + u) M : ℝ)| := fun p hp => by
      have ha_cop := hA_copM p.1 (Finset.mem_product.mp hp).1; have hinner : ∑ u ∈ H, (quadPolyChar (p.2 + p.1 * u + Γ) M : ℝ) = (quadPolyChar p.1 M : ℝ) * ∑ u ∈ H, (quadPolyChar (yOf p + u) M : ℝ) := (by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_; have hcongr : M ∣ (p.2 + p.1 * u + Γ) - p.1 * (yOf p + u) := (by simpa [show (p.2 + p.1 * u + Γ) - p.1 * (yOf p + u) = p.2 + Γ - p.1 * yOf p by ring] using (hyOf p hp).2); have hq := quadPolyChar_congr hcongr; rw [quadPolyChar_mul_left h2] at hq; exact_mod_cast hq); rw [hinner, abs_mul]
      have hq1 : |(quadPolyChar p.1 M : ℝ)| = 1 := (by have hsq : (quadPolyChar p.1 M : ℝ) ^ 2 = 1 := (by exact_mod_cast quadPolyChar_sq_of_isCoprime ha_cop hMm.ne_zero); nlinarith [sq_abs (quadPolyChar p.1 M : ℝ), abs_nonneg (quadPolyChar p.1 M : ℝ)])
      rw [hq1, one_mul]
    calc |(∑ p ∈ A ×ˢ V, ∑ u ∈ H, (quadPolyChar (p.2 + p.1 * u + Γ) M : ℝ))|
        ≤ ∑ p ∈ A ×ˢ V, |∑ u ∈ H, (quadPolyChar (p.2 + p.1 * u + Γ) M : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ p ∈ A ×ˢ V, |∑ u ∈ H, (quadPolyChar (yOf p + u) M : ℝ)| := Finset.sum_congr rfl hterm_abs
      _ = ∑ y ∈ Y, ∑ p ∈ (A ×ˢ V).filter (fun p => yOf p = y), |∑ u ∈ H, (quadPolyChar (y + u) M : ℝ)| := by rw [← Finset.sum_fiberwise_of_maps_to (t := Y) (g := yOf) fun p hp => (hyOf p hp).1]; exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
      _ = ∑ y ∈ Y, (nuCountFq M Γ A V y : ℝ) * |∑ u ∈ H, (quadPolyChar (y + u) M : ℝ)| := by
          refine Finset.sum_congr rfl fun y hy => ?_
          have hfeq : (A ×ˢ V).filter (fun p => yOf p = y) = (A ×ˢ V).filter (fun p => M ∣ (p.2 + Γ - p.1 * y)) := by
            ext p; simp only [Finset.mem_filter]; constructor; · rintro ⟨hp, rfl⟩; exact ⟨hp, (hyOf p hp).2⟩
            · rintro ⟨hp, hdvd⟩; obtain ⟨_, _, hu⟩ := huniq p hp; exact ⟨hp, (hu (yOf p) (hyOf p hp)).trans (hu y ⟨hy, hdvd⟩).symm⟩
          rw [hfeq]; simp [nuCountFq]
  have hhold := holder_three_factor Y (fun y => (nuCountFq M Γ A V y : ℝ))
    (fun y => |∑ u ∈ H, (quadPolyChar (y + u) M : ℝ)|) (fun _ _ => Nat.cast_nonneg _) (fun _ _ => abs_nonneg _) hr
  have hS1 : ∑ y ∈ Y, (nuCountFq M Γ A V y : ℝ) = (A.card : ℝ) * Vc := (by have h1 : (∑ y ∈ Y, (nuCountFq M Γ A V y : ℝ)) = ((A.card * V.card : ℕ) : ℝ) := (by exact_mod_cast sum_nuCountFq_eq hMm hMd hA_copM); rw [h1, Nat.cast_mul]; congr 1; dsimp only [V, Vc, q]; exact_mod_cast card_monicsFinsetFq Fq m0)
  have hS2 : ∑ y ∈ Y, (nuCountFq M Γ A V y : ℝ) ^ 2 ≤ 2 * (A.card : ℝ) * Vc := (by have h1 : ∑ y ∈ Y, (nuCountFq M Γ A V y : ℝ) ^ 2 ≤ ((2 * A.card * V.card : ℕ) : ℝ) := (by exact_mod_cast sum_nuCountFq_sq_le_twice hMm hMd (by omega) hsum hA_sub hA_copM hA_cop); have hVc : (V.card : ℝ) = Vc := (by dsimp only [V, Vc, q]; exact_mod_cast card_monicsFinsetFq Fq m0); simpa [Nat.cast_mul, hVc, mul_assoc] using h1)
  have hS3 : ∑ y ∈ Y, |∑ u ∈ H, (quadPolyChar (y + u) M : ℝ)| ^ (2 * r) ≤ C_r ^ (normalizedFactors M).toFinset.card * (B ^ r * Q + B ^ (2 * r) * Real.sqrt Q) := by
    have hsq : ∀ y : Fq[X], |∑ u ∈ H, (quadPolyChar (y + u) M : ℝ)| ^ (2 * r) = (∑ u ∈ H, (quadPolyChar (y + u) M : ℝ)) ^ (2 * r) := fun y => (by rw [pow_mul, sq_abs, ← pow_mul])
    simp_rw [hsq]; simpa [W2rFq, Y, H, Q, B, q, hMd] using composite_W2r_bound_gen h2 hMm hMsf h hr
  have hS_cast : ∑ v ∈ monicsFinsetFq Fq m0, (quadPolyChar (v + Γ) M : ℝ) = (S : ℝ) := (by dsimp only [S, V]; push_cast; rfl); rw [hS_cast]
  calc (|(S : ℝ)| * (A.card : ℝ) * B) ^ (2 * r)
      ≤ (∑ y ∈ Y, (nuCountFq M Γ A V y : ℝ) * |∑ u ∈ H, (quadPolyChar (y + u) M : ℝ)|) ^ (2 * r) :=
        pow_le_pow_left₀ (by positivity) habs_le (2 * r)
    _ ≤ (∑ y ∈ Y, (nuCountFq M Γ A V y : ℝ)) ^ (2 * r - 2) * (∑ y ∈ Y, (nuCountFq M Γ A V y : ℝ) ^ 2) * (∑ y ∈ Y, |∑ u ∈ H, (quadPolyChar (y + u) M : ℝ)| ^ (2 * r)) := hhold
    _ ≤ ((A.card : ℝ) * Vc) ^ (2 * r - 2) * (2 * (A.card : ℝ) * Vc) * (C_r ^ (normalizedFactors M).toFinset.card * (B ^ r * Q + B ^ (2 * r) * Real.sqrt Q)) := by
        rw [hS1]; refine mul_le_mul (mul_le_mul_of_nonneg_left hS2 (by positivity)) hS3
          (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
/-- Explicit-`A` `F_3[T]` Burgess theorem directly calling `Part3.sum_nuCount_sq_le_twice` and `composite_W2r_bound`. -/
theorem burgess_explicit_A_F3 {M Γ : F3Poly} {D m0 dA h r : ℕ} (hMm : M.Monic) (hMsf : Squarefree M) (hMd : M.natDegree = D) (hr : 1 ≤ r) (hdAh : dA + h ≤ m0) (hsum : dA + m0 ≤ D) {A : Finset F3Poly} (hA_sub : A ⊆ AllMod3Lagrange.monicsFinset dA) (hA_copM : ∀ a ∈ A, IsCoprime a M) (hA_cop : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → IsCoprime a a') : let Q : ℝ := (3 : ℝ) ^ D; let Vc : ℝ := (3 : ℝ) ^ m0; let B : ℝ := (3 : ℝ) ^ h
    let C_r : ℝ := (AllMod3Lagrange.doubleFactorialOdd r : ℝ) + (4 * r : ℝ)
    (|(∑ v ∈ AllMod3Lagrange.monicsFinset m0, (jacobiF3 (v + Γ) M : ℝ))| * (A.card : ℝ) * B) ^ (2 * r) ≤ ((A.card : ℝ) * Vc) ^ (2 * r - 2) * (2 * (A.card : ℝ) * Vc) * (C_r ^ (normalizedFactors M).toFinset.card * (B ^ r * Q + B ^ (2 * r) * Real.sqrt Q)) := by
  have h := burgess_core_Fq (Fq := ZMod 3) (Γ := Γ) (by decide : (2 : ZMod 3) ≠ 0) hMm hMsf hMd hr hdAh hsum
    (by simpa only [monicsFinsetFq_eq_F3] using hA_sub) hA_copM hA_cop
  have _ := @AllMod3Lagrange.sum_nuCount_sq_le_twice M Γ D m0 dA hMm hMd (by omega) hsum A hA_sub hA_copM hA_cop; simpa only [ZMod.card, Nat.cast_ofNat, monicsFinsetFq_eq_F3, ← jacobiF3_eq_quadPolyChar hMm] using h
lemma card_omega_le {Fq : Type*} [Field Fq] [DecidableEq Fq] [Fintype Fq] {M : Fq[X]} (hMm : M.Monic) (hMsf : Squarefree M) {k : ℕ} (hk : 1 ≤ k) : (normalizedFactors M).toFinset.card ≤ (Fintype.card Fq) ^ k + M.natDegree / k := by
  let S := (normalizedFactors M).toFinset; let S_sm := S.filter fun P => P.natDegree < k; let S_lg := S.filter fun P => k ≤ P.natDegree
  have hsplit : S.card = S_sm.card + S_lg.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext P; simp only [S_sm, S_lg, Finset.mem_union, Finset.mem_filter]; constructor
      · intro hP; by_cases hlt : P.natDegree < k
        · exact Or.inl ⟨hP, hlt⟩
        · exact Or.inr ⟨hP, Nat.le_of_not_lt hlt⟩
      · rintro (⟨hP, _⟩ | ⟨hP, _⟩) <;> exact hP
    · exact Finset.disjoint_left.mpr fun P h1 h2 => by have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hsm_le : S_sm.card ≤ (Fintype.card Fq) ^ k := (by rw [← card_polyDegLTFinsetFq Fq k]; refine Finset.card_le_card fun P hP => mem_polyDegLTFinsetFq.mpr ?_; rcases Finset.mem_filter.mp hP with ⟨hPS, hlt⟩; have hP0 := (irreducible_of_normalized_factor P (Multiset.mem_toFinset.mp hPS)).ne_zero; rw [Polynomial.degree_eq_natDegree hP0]; exact WithBot.coe_lt_coe.mpr hlt)
  have hlg_le : S_lg.card ≤ M.natDegree / k := by
    have hmul : k * S_lg.card ≤ M.natDegree := by
      calc k * S_lg.card = ∑ _P ∈ S_lg, k := by simp [mul_comm]
        _ ≤ ∑ P ∈ S_lg, P.natDegree := Finset.sum_le_sum fun P hP => (Finset.mem_filter.mp hP).2
        _ ≤ ∑ P ∈ S, P.natDegree := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = M.natDegree := natDegree_prod_factors_eq hMm hMsf
    exact Nat.le_div_iff_mul_le (by omega) |>.mpr (by linarith)
  dsimp only [S] at hsplit; omega
lemma card_monic_irred_ge {Fq : Type*} [Field Fq] [DecidableEq Fq] [Fintype Fq] {d : ℕ} (hd : 1 ≤ d) : let q := Fintype.card Fq
    q ^ d ≤ d * ((monicsFinsetFq Fq d).filter Irreducible).card + q ^ (d / 2 + 1) := by
  intro q; have hq2 : 2 ≤ q := Fintype.one_lt_card; let Pd : Fq[X] := X ^ (q ^ d) - X; have hchar_dvd : (q : Fq) = 0 := (by obtain ⟨n, _, hcard⟩ := FiniteField.card Fq (ringChar Fq); have hcard_char : ringChar Fq ∣ q := (by dsimp only [q]; rw [hcard]; exact dvd_pow_self _ n.ne_zero); exact (ringChar.spec Fq q).mpr hcard_char)
  have hderiv : derivative Pd = -1 := (by dsimp only [Pd]; rw [map_sub, derivative_X_pow, derivative_X, Nat.cast_pow, hchar_dvd, zero_pow (by omega : d ≠ 0), map_zero, zero_mul, zero_sub]); have hsep : Pd.Separable := ⟨0, -1, by rw [hderiv]; ring⟩; let E := Pd.SplittingField; let PdE := Pd.map (algebraMap Fq E)
  have hPd_deg : Pd.natDegree = q ^ d := (by have hlt : (X : Fq[X]).degree < (X ^ (q ^ d) : Fq[X]).degree := (by rw [degree_X, degree_X_pow]; exact WithBot.coe_lt_coe.mpr (lt_of_lt_of_le (by omega : 1 < 2) (le_trans hq2 (Nat.le_self_pow (by omega) q)))); dsimp only [Pd]; rw [sub_eq_add_neg, natDegree_add_eq_left_of_degree_lt (by rwa [degree_neg]), natDegree_X_pow])
  have hPd0 : Pd ≠ 0 := fun h => (by rw [h, natDegree_zero] at hPd_deg; have := Nat.pow_pos (by omega : 0 < q) (n := d); omega); let rootsE : Finset E := PdE.roots.toFinset; have hcard_roots : rootsE.card = q ^ d := (by rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep.map), ← (Polynomial.SplittingField.splits Pd).natDegree_eq_card_roots, Polynomial.natDegree_map_eq_of_injective (algebraMap Fq E).injective, hPd_deg])
  have halg : ∀ α ∈ rootsE, IsIntegral Fq α := fun α hα => by
    refine ⟨Pd, ?_, ?_⟩; · dsimp only [Pd]; rw [sub_eq_add_neg]; have hlt : (-(X : Fq[X])).degree < (X ^ (q ^ d) : Fq[X]).degree := (by rw [degree_neg, degree_X, degree_X_pow]; exact WithBot.coe_lt_coe.mpr (lt_of_lt_of_le (by omega : 1 < 2) (le_trans hq2 (Nat.le_self_pow (by omega) q)))); exact (monic_X_pow (q ^ d)).add_of_left hlt
    · have hrt := (Polynomial.mem_roots (Polynomial.map_ne_zero hPd0)).mp (Multiset.mem_toFinset.mp hα); simpa [Polynomial.IsRoot, Polynomial.eval_map] using hrt
  let I_d := (monicsFinsetFq Fq d).filter Irreducible; let good : Finset E := rootsE.filter fun α => (minpoly Fq α).natDegree = d; let bad : Finset E := rootsE.filter fun α => (minpoly Fq α).natDegree ≠ d
  have hsplit : rootsE.card = good.card + bad.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext α; simp only [good, bad, Finset.mem_union, Finset.mem_filter]; tauto
    · exact Finset.disjoint_left.mpr fun α h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hgood_le : good.card ≤ d * I_d.card := by
    have hmaps : ∀ α ∈ good, minpoly Fq α ∈ I_d := fun α hα => (by rcases Finset.mem_filter.mp hα with ⟨hαr, hdeg⟩; have hint := halg α hαr; exact Finset.mem_filter.mpr ⟨mem_monicsFinsetFq.mpr ⟨minpoly.monic hint, hdeg⟩, minpoly.irreducible hint⟩); rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ P ∈ I_d, (good.filter fun α => minpoly Fq α = P).card
        ≤ ∑ _P ∈ I_d, d := Finset.sum_le_sum fun P hP => by
          rcases mem_monicsFinsetFq.mp (Finset.mem_filter.mp hP).1 with ⟨hPm, hPd'⟩; have hPE0 : P.map (algebraMap Fq E) ≠ 0 := Polynomial.map_ne_zero hPm.ne_zero; have hsub : good.filter (fun α => minpoly Fq α = P) ⊆ (P.map (algebraMap Fq E)).roots.toFinset := fun α hα => (by rcases Finset.mem_filter.mp hα with ⟨_, rfl⟩; exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPE0).mpr (by rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]; exact minpoly.aeval Fq α)))
          calc (good.filter fun α => minpoly Fq α = P).card ≤ (P.map (algebraMap Fq E)).roots.toFinset.card := Finset.card_le_card hsub
            _ ≤ (P.map (algebraMap Fq E)).roots.card := Multiset.toFinset_card_le _
            _ ≤ (P.map (algebraMap Fq E)).natDegree := Polynomial.card_roots' _
            _ = d := by rw [Polynomial.natDegree_map_eq_of_injective (algebraMap Fq E).injective, hPd']
      _ = d * I_d.card := by simp [mul_comm]
  have hbad_le : bad.card ≤ q ^ (d / 2 + 1) := by
    have hbad_sub : bad ⊆ (Finset.Ico 1 (d / 2 + 1)).biUnion fun e =>
        ((X ^ (q ^ e) - X : Fq[X]).map (algebraMap Fq E)).roots.toFinset := fun α hα => by
      rcases Finset.mem_filter.mp hα with ⟨hαr, hne_d⟩; have hint := halg α hαr; set P := minpoly Fq α; set e := P.natDegree; have he_pos : 1 ≤ e := Nat.succ_le_of_lt (minpoly.natDegree_pos hint); have hPi : Irreducible P := minpoly.irreducible hint; have : Fact (Irreducible P) := ⟨hPi⟩; have : Module.Finite Fq (AdjoinRoot P) := (AdjoinRoot.powerBasis hPi.ne_zero).finite; have : Finite (AdjoinRoot P) := Module.finite_of_finite Fq; let _ : Fintype (AdjoinRoot P) := Fintype.ofFinite (AdjoinRoot P)
      have hcardP : Fintype.card (AdjoinRoot P) = q ^ e := (by rw [← Nat.card_eq_fintype_card, card_adjoinRoot_eq]); have hpow_root : (AdjoinRoot.root P) ^ (q ^ e) = AdjoinRoot.root P := (by rw [← hcardP]; exact FiniteField.pow_card (AdjoinRoot.root P)); have hPe_dvd : P ∣ X ^ (q ^ e) - X := (by rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, hpow_root, sub_self])
      have hα_qe : α ^ (q ^ e) = α := (by have h0 := Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hPe_dvd (minpoly.aeval Fq α); simp only [map_sub, map_pow, Polynomial.aeval_X] at h0; exact sub_eq_zero.mp h0); have hα_qd : α ^ (q ^ d) = α := (by have h0 := (Polynomial.mem_roots (Polynomial.map_ne_zero hPd0)).mp (Multiset.mem_toFinset.mp hαr); rw [Polynomial.IsRoot, Polynomial.eval_map] at h0; simp only [Pd, eval₂_sub, eval₂_X_pow, eval₂_X] at h0; exact sub_eq_zero.mp h0)
      have he_dvd_d : e ∣ d := by
        have hpow_mod : ∀ t : ℕ, α ^ (q ^ (t * e + d % e)) = α ^ (q ^ (d % e)) := fun t => (by induction t with | zero => simp | succ t iht => rw [show (t + 1) * e + d % e = e + (t * e + d % e) by ring, pow_add, pow_mul, hα_qe, iht])
        have hα_rem : α ^ (q ^ (d % e)) = α := (by have := hpow_mod (d / e); rw [mul_comm, Nat.div_add_mod d e, hα_qd] at this; exact this.symm); by_contra hndvd; have hrem_pos : 0 < d % e := Nat.pos_of_ne_zero fun hz => hndvd (Nat.dvd_of_mod_eq_zero hz); have hrem_lt : d % e < e := Nat.mod_lt d (by omega); have hsub_dvd : P ∣ X ^ (q ^ (d % e)) - X := minpoly.dvd Fq α (by simp [hα_rem])
        have hrem_eq : ∀ x : AdjoinRoot P, x ^ (q ^ (d % e)) = x := fun x => by
          obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
          have hP_f : ∀ g : Fq[X], (AdjoinRoot.mk P g) ^ (q ^ (d % e)) = AdjoinRoot.mk P g := fun g => by
            induction g using Polynomial.induction_on' with
            | add p1 p2 hp1 hp2 =>
              have : CharP (AdjoinRoot P) (ringChar Fq) := charP_of_injective_algebraMap (algebraMap Fq (AdjoinRoot P)).injective (ringChar Fq); obtain ⟨n, hprime, hcard⟩ := FiniteField.card Fq (ringChar Fq); have : Fact (Nat.Prime (ringChar Fq)) := ⟨hprime⟩; have hq_eq : q = (ringChar Fq) ^ (n : ℕ) := hcard; rw [map_add, hq_eq, ← pow_mul, add_pow_char_pow, pow_mul, ← hq_eq, hp1, hp2]
            | monomial k c =>
              have hc_pow : ∀ t : ℕ, c ^ (q ^ t) = c := fun t => (by induction t with | zero => simp | succ t iht => rw [pow_succ, pow_mul, iht]; exact FiniteField.pow_card c)
              rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, mul_pow, AdjoinRoot.mk_C, ← map_pow, hc_pow (d % e), map_pow, AdjoinRoot.mk_X, ← pow_mul, mul_comm k, pow_mul]; have hrt : (AdjoinRoot.root P) ^ (q ^ (d % e)) = AdjoinRoot.root P := (by have h0 : AdjoinRoot.mk P (X ^ (q ^ (d % e)) - X) = 0 := AdjoinRoot.mk_eq_zero.mpr hsub_dvd; rw [map_sub, map_pow, AdjoinRoot.mk_X] at h0; exact sub_eq_zero.mp h0); rw [hrt]
          exact hP_f f
        have hpoly0 : (X ^ (q ^ (d % e)) - X : (AdjoinRoot P)[X]) ≠ 0 := fun hz => (by have := congrArg (fun f : (AdjoinRoot P)[X] => f.coeff (q ^ (d % e))) hz; have hgt : 1 < q ^ (d % e) := lt_of_lt_of_le (by omega : 1 < 2) (le_trans hq2 (Nat.le_self_pow (by omega) q)); have hne1 : 1 ≠ q ^ (d % e) := (by omega); simp [coeff_X, hne1] at this)
        have hle_card : Fintype.card (AdjoinRoot P) ≤ q ^ (d % e) := by
          have hsub_u : (Finset.univ : Finset (AdjoinRoot P)) ⊆ (X ^ (q ^ (d % e)) - X : (AdjoinRoot P)[X]).roots.toFinset := fun x _ => Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpoly0).mpr (by simp [hrem_eq x]))
          calc Fintype.card (AdjoinRoot P) ≤ (X ^ (q ^ (d % e)) - X : (AdjoinRoot P)[X]).roots.toFinset.card := Finset.card_le_card hsub_u
            _ ≤ (X ^ (q ^ (d % e)) - X : (AdjoinRoot P)[X]).roots.card := Multiset.toFinset_card_le _
            _ ≤ (X ^ (q ^ (d % e)) - X : (AdjoinRoot P)[X]).natDegree := Polynomial.card_roots' _
            _ ≤ q ^ (d % e) := le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by rw [natDegree_X_pow]) (by rw [natDegree_X]; exact le_trans (by omega : 1 ≤ 2) (le_trans hq2 (Nat.le_self_pow (by omega) q))))
        rw [hcardP] at hle_card; exact not_lt.mpr hle_card (Nat.pow_lt_pow_right hq2 hrem_lt)
      have he_half : e ≤ d / 2 := by
        rcases he_dvd_d with ⟨m, hm⟩
        have hm2 : 2 ≤ m := by
          by_contra hlt; have : m = 0 ∨ m = 1 := (by omega); rcases this with rfl | rfl; · simp at hm; omega
          · exact hne_d (by simpa using hm.symm)
        have : 2 * e ≤ d := (by nlinarith); omega
      have hPe0 : (X ^ (q ^ e) - X : Fq[X]).map (algebraMap Fq E) ≠ 0 := Polynomial.map_ne_zero fun hz => by have := congrArg (fun f : Fq[X] => f.coeff (q ^ e)) hz; have hgt : 1 < q ^ e := lt_of_lt_of_le (by omega : 1 < 2) (le_trans hq2 (Nat.le_self_pow (by omega) q)); have hne1 : 1 ≠ q ^ e := (by omega); simp [coeff_X, hne1] at this
      exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_Ico.mpr ⟨he_pos, by omega⟩, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPe0).mpr (by simp [hα_qe]))⟩
    calc bad.card ≤ ∑ e ∈ Finset.Ico 1 (d / 2 + 1), (((X ^ (q ^ e) - X : Fq[X]).map (algebraMap Fq E)).roots.toFinset).card := le_trans (Finset.card_le_card hbad_sub) Finset.card_biUnion_le
      _ ≤ ∑ e ∈ Finset.Ico 1 (d / 2 + 1), q ^ e := Finset.sum_le_sum fun e he => by
          have he1 : 1 ≤ e := (Finset.mem_Ico.mp he).1
          calc (((X ^ (q ^ e) - X : Fq[X]).map (algebraMap Fq E)).roots.toFinset).card
              ≤ (((X ^ (q ^ e) - X : Fq[X]).map (algebraMap Fq E)).roots).card := Multiset.toFinset_card_le _
            _ ≤ ((X ^ (q ^ e) - X : Fq[X]).map (algebraMap Fq E)).natDegree := Polynomial.card_roots' _
            _ ≤ (X ^ (q ^ e) - X : Fq[X]).natDegree := Polynomial.natDegree_map_le
            _ ≤ q ^ e := le_trans (Polynomial.natDegree_sub_le _ _)
                (max_le (by rw [natDegree_X_pow]) (by rw [natDegree_X]; exact le_trans (by omega : 1 ≤ 2) (le_trans hq2 (Nat.le_self_pow (by omega) q))))
      _ ≤ q ^ (d / 2 + 1) := by
          have hgeom : ∀ k : ℕ, ∑ e ∈ Finset.Ico 1 (k + 1), q ^ e ≤ q ^ (k + 1) := fun k => (by induction k with | zero => simp | succ k ih => rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1)]; have h2q : q ^ (k + 1) + q ^ (k + 1) ≤ q ^ (k + 1 + 1) := (by rw [pow_succ, ← mul_two]; exact Nat.mul_le_mul_left (q ^ (k + 1)) hq2); omega)
          exact hgeom (d / 2)
  dsimp only [I_d] at hgood_le; omega
lemma exists_coprime_irred_set {Fq : Type*} [Field Fq] [DecidableEq Fq] [Fintype Fq] {M : Fq[X]} (hM0 : M ≠ 0) {dA : ℕ} (hdA : 1 ≤ dA) : let q := Fintype.card Fq
    ∃ A : Finset Fq[X], A ⊆ monicsFinsetFq Fq dA ∧ (∀ a ∈ A, IsCoprime a M) ∧ (∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → IsCoprime a a') ∧ q ^ dA ≤ dA * A.card + q ^ (dA / 2 + 1) + M.natDegree := by
  intro q; let I_d := (monicsFinsetFq Fq dA).filter Irreducible; let A := I_d.filter fun P => ¬ (P ∣ M); let B := I_d.filter fun P => P ∣ M
  have hsplit : I_d.card = A.card + B.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext P; simp only [A, B, Finset.mem_union, Finset.mem_filter]; tauto
    · exact Finset.disjoint_left.mpr fun P h1 h2 => (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hB_le : dA * B.card ≤ M.natDegree := by
    have hprod_dvd : (∏ P ∈ B, P) ∣ M := by
      have haux : ∀ T : Finset Fq[X], T ⊆ B → (∏ P ∈ T, P) ∣ M := fun T => by
        induction T using Finset.induction_on with
        | empty => intro _; simp
        | insert P T' hPT' ih =>
          intro hsub; rw [Finset.prod_insert hPT']; have hPB := hsub (Finset.mem_insert_self P T'); have hPm := (mem_monicsFinsetFq.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hPB).1).1).1; have hPi := (Finset.mem_filter.mp (Finset.mem_filter.mp hPB).1).2
          have hcop : IsCoprime P (∏ Q ∈ T', Q) := IsCoprime.prod_right fun Q hQT' => by
            have hQB := hsub (Finset.mem_insert_of_mem hQT')
            exact isCoprime_of_distinct_monic_irred hPm hPi
              (mem_monicsFinsetFq.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hQB).1).1).1
              (Finset.mem_filter.mp (Finset.mem_filter.mp hQB).1).2 (fun h => hPT' (h ▸ hQT'))
          exact hcop.mul_dvd (Finset.mem_filter.mp hPB).2 (ih (Finset.Subset.trans (Finset.subset_insert P T') hsub))
      exact haux B (Finset.Subset.refl B)
    have hdeg_prod : (∏ P ∈ B, P).natDegree = dA * B.card := by
      rw [Polynomial.natDegree_prod B (fun P => P) fun P hP => (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).2.ne_zero]
      calc ∑ P ∈ B, P.natDegree = ∑ _P ∈ B, dA := Finset.sum_congr rfl fun P hP =>
            (mem_monicsFinsetFq.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).1).2
        _ = dA * B.card := by simp [mul_comm]
    rw [← hdeg_prod]; exact Polynomial.natDegree_le_of_dvd hprod_dvd hM0
  refine ⟨A, Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _), ?_, ?_, ?_⟩
  · intro a ha; rcases Finset.mem_filter.mp ha with ⟨haI, hndvd⟩; have hPi := (Finset.mem_filter.mp haI).2
    exact EuclideanDomain.isCoprime_of_dvd (fun h => hPi.ne_zero h.1) fun p hp _ hpA hpM => by
      rcases hpA with ⟨r, hr⟩; rcases hPi.isUnit_or_isUnit hr with hpu | hru; · exact absurd hpu hp
      · exact hndvd (dvd_trans (by rcases hru.exists_right_inv with ⟨v, hv⟩; exact ⟨v, by rw [hr, mul_assoc, hv, mul_one]⟩) hpM)
  · intro a ha a' ha' hne; have haI := (Finset.mem_filter.mp ha).1; have ha'I := (Finset.mem_filter.mp ha').1
    exact isCoprime_of_distinct_monic_irred (mem_monicsFinsetFq.mp (Finset.mem_filter.mp haI).1).1
      (Finset.mem_filter.mp haI).2 (mem_monicsFinsetFq.mp (Finset.mem_filter.mp ha'I).1).1
      (Finset.mem_filter.mp ha'I).2 hne
  · have hge := card_monic_irred_ge (Fq := Fq) hdA; have hmul : dA * I_d.card = dA * A.card + dA * B.card := (by rw [hsplit, mul_add]); dsimp only [q, I_d] at hge hmul ⊢; omega
/-- **Bridge `B3` Generic Theorem**: Fully unconditional Burgess bound over any odd-char finite field `Fq` (zero analytic axioms, automatic construction of `A`, exact `Part3.burgessSaving r α` exponent!). -/
theorem burgess_unconditional_Fq {Fq : Type*} [Field Fq] [DecidableEq Fq] [Fintype Fq] (h2 : (2 : Fq) ≠ 0) {M Γ : Fq[X]} {D m0 r : ℕ} (hMm : M.Monic) (hMsf : Squarefree M) (hMd : M.natDegree = D) (hr : 1 ≤ r) (hD0 : 1 ≤ D) (hm0_lo : D / (2 * r) + 1 ≤ m0) (hm0_hi : 2 * m0 - D / (2 * r) ≤ D) (hlarge : (Fintype.card Fq) ^ ((m0 - D / (2 * r)) / 2 + 1) + D ≤ (Fintype.card Fq) ^ (m0 - D / (2 * r)) / 2) : let q : ℝ := Fintype.card Fq
    let C_r : ℝ := (AllMod3Lagrange.doubleFactorialOdd r : ℝ) + (4 * r : ℝ); let δ : ℝ := (((m0 : ℝ) / (D : ℝ)) - ((r : ℝ) + 1) / (4 * (r : ℝ))) / (r : ℝ)
    |(∑ v ∈ monicsFinsetFq Fq m0, (quadPolyChar (v + Γ) M : ℝ))| ^ (2 * r) ≤ (8 * (m0 : ℝ) * q ^ (r + 1) * C_r ^ (normalizedFactors M).toFinset.card) * (q ^ m0) ^ (2 * r) * q ^ (-(2 * (r : ℝ) * δ * (D : ℝ))) := by
  intro q C_r δ; set h := D / (2 * r); set dA := m0 - h; have hdA1 : 1 ≤ dA := (by omega); have hdAh : dA + h ≤ m0 := (by omega); have hsum : dA + m0 ≤ D := (by omega); obtain ⟨A, hA_sub, hA_copM, hA_cop, hA_lb⟩ := exists_coprime_irred_set (Fq := Fq) hMm.ne_zero hdA1; have hA_card_lb : (Fintype.card Fq) ^ dA ≤ 2 * dA * A.card := (by rw [hMd] at hA_lb; have h1 : (Fintype.card Fq) ^ dA - (Fintype.card Fq) ^ dA / 2 ≤ dA * A.card := (by omega); have h2 : 2 * dA * A.card = 2 * (dA * A.card) := (by ring); omega)
  have hA_pos : 0 < A.card := (by by_contra h0; push Not at h0; have : A.card = 0 := (by omega); rw [this, mul_zero] at hA_card_lb; have := Nat.pow_pos (Fintype.card_pos (α := Fq)) (n := dA); omega); have hcore := burgess_core_Fq (Γ := Γ) h2 hMm hMsf hMd hr hdAh hsum hA_sub hA_copM hA_cop; have hqp : (0 : ℝ) < q := (by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := Fq)); have hq1 : (1 : ℝ) ≤ q := (by dsimp only [q]; exact Nat.one_le_cast.mpr Fintype.card_pos); have hAp : (0 : ℝ) < A.card := (by exact_mod_cast hA_pos); have hBp : (0 : ℝ) < q ^ h := (by positivity)
  have hdiv : |(∑ v ∈ monicsFinsetFq Fq m0, (quadPolyChar (v + Γ) M : ℝ))| ^ (2 * r) ≤ 2 * C_r ^ (normalizedFactors M).toFinset.card * (q ^ m0) ^ (2 * r - 1) * (A.card : ℝ)⁻¹ * ((q ^ h) ^ r * q ^ D + (q ^ h) ^ (2 * r) * Real.sqrt (q ^ D)) / (q ^ h) ^ (2 * r) := by
    have hmul_pos : 0 < ((A.card : ℝ) * q ^ h) ^ (2 * r) := (by positivity)
    have hrewrite : (|(∑ v ∈ monicsFinsetFq Fq m0, (quadPolyChar (v + Γ) M : ℝ))| * (A.card : ℝ) * q ^ h) ^ (2 * r) =
        |(∑ v ∈ monicsFinsetFq Fq m0, (quadPolyChar (v + Γ) M : ℝ))| ^ (2 * r) * ((A.card : ℝ) * q ^ h) ^ (2 * r) := by ring
    dsimp only at hcore; rw [hrewrite] at hcore; have hstep := (le_div_iff₀ hmul_pos).mpr hcore; refine le_trans hstep (le_of_eq ?_)
    have hA_pow : ((A.card : ℝ) * q ^ m0) ^ (2 * r - 2) * (2 * (A.card : ℝ) * q ^ m0) = 2 * (A.card : ℝ) ^ (2 * r - 1) * (q ^ m0) ^ (2 * r - 1) := by
      rw [mul_pow]; have h1 : 2 * r - 2 + 1 = 2 * r - 1 := (by omega)
      calc (A.card : ℝ) ^ (2 * r - 2) * (q ^ m0) ^ (2 * r - 2) * (2 * (A.card : ℝ) * q ^ m0)
          = 2 * ((A.card : ℝ) ^ (2 * r - 2) * (A.card : ℝ)) * ((q ^ m0) ^ (2 * r - 2) * q ^ m0) := (by ring)
        _ = 2 * (A.card : ℝ) ^ (2 * r - 1) * (q ^ m0) ^ (2 * r - 1) := by rw [← pow_succ, ← pow_succ, h1]
    have hA_pow2 : (A.card : ℝ) ^ (2 * r) = (A.card : ℝ) ^ (2 * r - 1) * (A.card : ℝ) := (by rw [← pow_succ, show 2 * r - 1 + 1 = 2 * r by omega]); rw [hA_pow, mul_pow, hA_pow2]; field_simp [ne_of_gt hAp, ne_of_gt hBp, pow_ne_zero (2 * r - 1) (ne_of_gt hAp)]; rfl
  have hAinv : (A.card : ℝ)⁻¹ ≤ 2 * (m0 : ℝ) / q ^ dA := (by have hlb_r : q ^ dA ≤ 2 * (dA : ℝ) * (A.card : ℝ) := (by dsimp only [q]; exact_mod_cast hA_card_lb); have hdA_le : (dA : ℝ) ≤ (m0 : ℝ) := (by exact_mod_cast Nat.sub_le m0 h); have h1 : q ^ dA ≤ 2 * (m0 : ℝ) * (A.card : ℝ) := le_trans hlb_r (by nlinarith); rw [inv_eq_one_div, div_le_div_iff₀ hAp (by positivity : (0 : ℝ) < q ^ dA)]; linarith)
  have hQ_part : ((q ^ h) ^ r * q ^ D + (q ^ h) ^ (2 * r) * Real.sqrt (q ^ D)) / (q ^ h) ^ (2 * r) ≤ 2 * q ^ r * Real.sqrt (q ^ D) := by
    have h1 : (q ^ h) ^ r * q ^ D / (q ^ h) ^ (2 * r) ≤ q ^ r * Real.sqrt (q ^ D) := by
      have h2rh : D ≤ 2 * r * h + 2 * r := (by have hdm : 2 * r * h + D % (2 * r) = D := Nat.div_add_mod D (2 * r); have hlt : D % (2 * r) < 2 * r := Nat.mod_lt D (by omega); omega); rw [div_le_iff₀ (by positivity : (0 : ℝ) < (q ^ h) ^ (2 * r))]; have hsq_eq : q ^ D = Real.sqrt (q ^ D) * Real.sqrt (q ^ D) := (Real.mul_self_sqrt (by positivity)).symm
      have hsqrt_le : Real.sqrt (q ^ D) ≤ q ^ (r * h + r) := (by have hsq_le : (Real.sqrt (q ^ D)) ^ 2 ≤ (q ^ (r * h + r)) ^ 2 := (by rw [Real.sq_sqrt (by positivity), ← pow_mul]; exact pow_le_pow_right₀ hq1 (by linarith)); nlinarith [Real.sqrt_nonneg (q ^ D), show (0 : ℝ) ≤ q ^ (r * h + r) by positivity])
      calc (q ^ h) ^ r * q ^ D = (q ^ h) ^ r * Real.sqrt (q ^ D) * Real.sqrt (q ^ D) := by
            conv_lhs => rw [hsq_eq]
            ring
        _ ≤ (q ^ h) ^ r * q ^ (r * h + r) * Real.sqrt (q ^ D) := by have := mul_le_mul_of_nonneg_left hsqrt_le (by positivity : (0 : ℝ) ≤ (q ^ h) ^ r); nlinarith [Real.sqrt_nonneg (q ^ D)]
        _ = q ^ r * Real.sqrt (q ^ D) * (q ^ h) ^ (2 * r) := by rw [← pow_mul, ← pow_mul, pow_add, ← pow_add, ← pow_add]; ring_nf
    have h2' : (q ^ h) ^ (2 * r) * Real.sqrt (q ^ D) / (q ^ h) ^ (2 * r) ≤ q ^ r * Real.sqrt (q ^ D) := (by rw [mul_div_cancel_left₀ _ (by positivity)]; simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ hq1 (n := r)) (Real.sqrt_nonneg (q ^ D))); rw [add_div]; linarith
  have hexp : (q ^ m0) ^ (2 * r - 1) * (q ^ dA)⁻¹ * (q ^ r * Real.sqrt (q ^ D)) ≤ q ^ (r + 1) * (q ^ m0) ^ (2 * r) * q ^ (-(2 * (r : ℝ) * δ * (D : ℝ))) := by
    have hq_dA : (q ^ dA)⁻¹ = (q ^ m0)⁻¹ * q ^ h := (by have hm_eq : m0 = dA + h := (by omega); rw [hm_eq, pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one])
    have hqh_le : q ^ h ≤ q ^ ((D : ℝ) / (2 * (r : ℝ))) := by
      rw [← Real.rpow_natCast q h]
      exact Real.rpow_le_rpow_of_exponent_le hq1 (by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (r : ℝ))]; have : h * (2 * r) ≤ D := (by rw [mul_comm]; exact Nat.mul_div_le D (2 * r))
        exact_mod_cast this)
    have hsqrt_eq : Real.sqrt (q ^ D) = q ^ ((D : ℝ) / 2) := (by rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast q D, ← Real.rpow_mul (le_of_lt hqp)]; ring_nf); have hVm : (q ^ m0) ^ (2 * r - 1) * (q ^ m0)⁻¹ = (q ^ m0) ^ (2 * r) * (q ^ m0)⁻¹ * (q ^ m0)⁻¹ := (by have h1 : (q ^ m0) ^ (2 * r) = (q ^ m0) ^ (2 * r - 1) * q ^ m0 := (by rw [← pow_succ, show 2 * r - 1 + 1 = 2 * r by omega]); rw [h1]; field_simp [pow_ne_zero m0 (ne_of_gt hqp)])
    have hrpow_id : (q ^ m0)⁻¹ * (q ^ m0)⁻¹ * q ^ ((D : ℝ) / (2 * (r : ℝ))) * q ^ ((D : ℝ) / 2) = q ^ (-(2 * (r : ℝ) * δ * (D : ℝ))) := (by rw [← Real.rpow_natCast q m0, ← Real.rpow_neg (le_of_lt hqp), ← Real.rpow_add hqp, ← Real.rpow_add hqp, ← Real.rpow_add hqp]; congr 1; dsimp only [δ]; have hDr : (D : ℝ) ≠ 0 := (by exact_mod_cast (by omega : D ≠ 0)); have hrr : (r : ℝ) ≠ 0 := (by exact_mod_cast (by omega : r ≠ 0)); field_simp [hDr, hrr]; ring); rw [hq_dA, hsqrt_eq]
    calc (q ^ m0) ^ (2 * r - 1) * ((q ^ m0)⁻¹ * q ^ h) * (q ^ r * q ^ ((D : ℝ) / 2))
        = ((q ^ m0) ^ (2 * r - 1) * (q ^ m0)⁻¹) * q ^ h * q ^ r * q ^ ((D : ℝ) / 2) := (by ring)
      _ = q ^ r * ((q ^ m0) ^ (2 * r) * ((q ^ m0)⁻¹ * (q ^ m0)⁻¹ * q ^ h * q ^ ((D : ℝ) / 2))) := by rw [hVm]; ring
      _ ≤ q ^ r * ((q ^ m0) ^ (2 * r) * ((q ^ m0)⁻¹ * (q ^ m0)⁻¹ * q ^ ((D : ℝ) / (2 * (r : ℝ))) * q ^ ((D : ℝ) / 2))) := by gcongr
      _ = q ^ r * (q ^ m0) ^ (2 * r) * q ^ (-(2 * (r : ℝ) * δ * (D : ℝ))) := by rw [hrpow_id]; ring
      _ ≤ q ^ (r + 1) * (q ^ m0) ^ (2 * r) * q ^ (-(2 * (r : ℝ) * δ * (D : ℝ))) := by have : q ^ r ≤ q ^ (r + 1) := pow_le_pow_right₀ hq1 (Nat.le_succ r); gcongr
  calc |(∑ v ∈ monicsFinsetFq Fq m0, (quadPolyChar (v + Γ) M : ℝ))| ^ (2 * r)
      ≤ 2 * C_r ^ (normalizedFactors M).toFinset.card * (q ^ m0) ^ (2 * r - 1) * (A.card : ℝ)⁻¹ * ((q ^ h) ^ r * q ^ D + (q ^ h) ^ (2 * r) * Real.sqrt (q ^ D)) / (q ^ h) ^ (2 * r) := hdiv
    _ = 2 * C_r ^ (normalizedFactors M).toFinset.card * (q ^ m0) ^ (2 * r - 1) * (A.card : ℝ)⁻¹ * (((q ^ h) ^ r * q ^ D + (q ^ h) ^ (2 * r) * Real.sqrt (q ^ D)) / (q ^ h) ^ (2 * r)) := by ring
    _ ≤ 2 * C_r ^ (normalizedFactors M).toFinset.card * (q ^ m0) ^ (2 * r - 1) * (2 * (m0 : ℝ) / q ^ dA) * (2 * q ^ r * Real.sqrt (q ^ D)) := by gcongr
    _ = 8 * (m0 : ℝ) * C_r ^ (normalizedFactors M).toFinset.card * ((q ^ m0) ^ (2 * r - 1) * (q ^ dA)⁻¹ * (q ^ r * Real.sqrt (q ^ D))) := by rw [div_eq_mul_inv]; ring
    _ ≤ 8 * (m0 : ℝ) * C_r ^ (normalizedFactors M).toFinset.card * (q ^ (r + 1) * (q ^ m0) ^ (2 * r) * q ^ (-(2 * (r : ℝ) * δ * (D : ℝ)))) := by gcongr
    _ = (8 * (m0 : ℝ) * q ^ (r + 1) * C_r ^ (normalizedFactors M).toFinset.card) * (q ^ m0) ^ (2 * r) * q ^ (-(2 * (r : ℝ) * δ * (D : ℝ))) := by ring
/-- **Bridge `B3` Headline Theorem (`F_3[T]`)**: Unconditional Burgess bound for `Part1.jacobiF3` recovering `Part3.burgessSaving r α` with zero analytic axioms. -/
theorem burgess_unconditional_F3 {M Γ : F3Poly} {D m0 r : ℕ} (hMm : M.Monic) (hMsf : Squarefree M) (hMd : M.natDegree = D) (hr : 1 ≤ r) (hD0 : 1 ≤ D) (hm0_lo : D / (2 * r) + 1 ≤ m0) (hm0_hi : 2 * m0 - D / (2 * r) ≤ D) (hlarge : 3 ^ ((m0 - D / (2 * r)) / 2 + 1) + D ≤ 3 ^ (m0 - D / (2 * r)) / 2) : let α : ℚ := (m0 : ℚ) / (D : ℚ)
    let C_r : ℝ := (AllMod3Lagrange.doubleFactorialOdd r : ℝ) + (4 * r : ℝ)
    |(∑ v ∈ AllMod3Lagrange.monicsFinset m0, (jacobiF3 (v + Γ) M : ℝ))| ^ (2 * r) ≤ (8 * (m0 : ℝ) * (3 : ℝ) ^ (r + 1) * C_r ^ (normalizedFactors M).toFinset.card) * ((3 : ℝ) ^ m0) ^ (2 * r) * (3 : ℝ) ^ (-(2 * (r : ℝ) * (AllMod3Lagrange.burgessSaving r α : ℝ) * (D : ℝ))) := by
  intro α C_r
  have h := burgess_unconditional_Fq (Fq := ZMod 3) (Γ := Γ) (by decide : (2 : ZMod 3) ≠ 0) hMm hMsf hMd hr hD0 hm0_lo hm0_hi
    (by simpa only [ZMod.card] using hlarge)
  have hδ : ((AllMod3Lagrange.burgessSaving r α : ℚ) : ℝ) = (((m0 : ℝ) / (D : ℝ)) - ((r : ℝ) + 1) / (4 * (r : ℝ))) / (r : ℝ) := (by unfold AllMod3Lagrange.burgessSaving AllMod3Lagrange.burgessAlphaCrit; dsimp only [α]; push_cast; rfl); rw [hδ]; simpa only [ZMod.card, Nat.cast_ofNat, monicsFinsetFq_eq_F3, ← jacobiF3_eq_quadPolyChar hMm] using h
end BridgeB3
/-! ## Section 4: Bridge `B4` (Unconditional Headline Theorems `5.1`–`5.4`) -/
section BridgeB4
lemma prefactor_rpow_le_eps {q : ℕ} (hq : 2 ≤ q) (C : ℝ) (hC : 1 ≤ C) (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → ∀ D ω : ℕ, D ≤ n → (∀ k : ℕ, 1 ≤ k → ω ≤ q ^ k + D / k) → (16 * (n : ℝ) * (q : ℝ) ^ 8 * C ^ ω) ≤ (q : ℝ) ^ (ε * (n : ℝ)) := by
  have hqp : (1 : ℝ) < (q : ℝ) := (by exact_mod_cast hq); have hq0 : (0 : ℝ) < (q : ℝ) := (by linarith); have hq2r : (2 : ℝ) ≤ (q : ℝ) := (by exact_mod_cast hq); obtain ⟨MC, hMC⟩ := exists_nat_gt C
  have hC_le_qM : C ≤ (q : ℝ) ^ MC := le_trans (le_of_lt hMC) (by
    have hpow : ∀ m : ℕ, (m : ℝ) ≤ (q : ℝ) ^ m := fun m => (by induction m with | zero => simp | succ m ih => rw [Nat.cast_succ, pow_succ]; have : (1 : ℝ) ≤ (q : ℝ) ^ m := one_le_pow₀ (le_of_lt hqp); nlinarith)
    exact hpow MC)
  obtain ⟨k0, hk0⟩ := exists_nat_gt ((MC : ℝ) / (ε / 2)); let k := max 1 k0; have hk1 : 1 ≤ k := le_max_left 1 k0; have hMC_div : (MC : ℝ) / (k : ℝ) ≤ ε / 2 := (by have hkp : (0 : ℝ) < (k : ℝ) := (by exact_mod_cast hk1); have hle : (MC : ℝ) / (ε / 2) ≤ (k : ℝ) := le_trans (le_of_lt hk0) (by exact_mod_cast le_max_right 1 k0); rw [div_le_iff₀ hkp]; have := (div_le_iff₀ (by linarith : (0 : ℝ) < ε / 2)).mp hle; linarith)
  let K : ℝ := 16 * (q : ℝ) ^ 8 * C ^ (q ^ k); have hK0 : 0 ≤ K := (by positivity); set α : ℝ := (q : ℝ) ^ (ε / 2); have hα_gt : 1 < α := Real.one_lt_rpow hqp (by linarith); set η : ℝ := α - 1; have hη_pos : 0 < η := (by linarith); obtain ⟨N1, hN1⟩ := exists_nat_gt (2 * K / η ^ 2); refine ⟨max 2 (N1 + 2), fun n hn D ω hDn hω => ?_⟩; have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hC_pow : C ^ ω ≤ C ^ (q ^ k) * (q : ℝ) ^ ((ε / 2) * (n : ℝ)) := by
    calc C ^ ω ≤ C ^ (q ^ k + D / k) := pow_le_pow_right₀ hC (hω k hk1)
      _ = C ^ (q ^ k) * C ^ (D / k) := pow_add C _ _
      _ ≤ C ^ (q ^ k) * ((q : ℝ) ^ MC) ^ (D / k) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hC_le_qM _) (by positivity)
      _ = C ^ (q ^ k) * (q : ℝ) ^ ((MC * (D / k) : ℕ) : ℝ) := by rw [← pow_mul]; congr 1; exact (Real.rpow_natCast (q : ℝ) _).symm
      _ ≤ C ^ (q ^ k) * (q : ℝ) ^ ((ε / 2) * (n : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (le_of_lt hqp) ?_) (by positivity); have hDk : ((D / k : ℕ) : ℝ) ≤ (n : ℝ) / (k : ℝ) := (by rw [le_div_iff₀ (by exact_mod_cast hk1 : (0 : ℝ) < k)]; exact_mod_cast le_trans (Nat.div_mul_le_self D k) hDn)
          calc ((MC * (D / k) : ℕ) : ℝ) ≤ (MC : ℝ) * ((n : ℝ) / (k : ℝ)) := by rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left hDk (Nat.cast_nonneg _)
            _ = ((MC : ℝ) / (k : ℝ)) * (n : ℝ) := by ring
            _ ≤ (ε / 2) * (n : ℝ) := mul_le_mul_of_nonneg_right hMC_div (Nat.cast_nonneg _)
  have hbern : K * (n : ℝ) ≤ (q : ℝ) ^ ((ε / 2) * (n : ℝ)) := by
    have hpow_ge : ∀ m : ℕ, 2 ≤ m → ((m * (m - 1) : ℕ) : ℝ) / 2 * η ^ 2 ≤ (1 + η) ^ m := fun m hm => by
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm1 : m = 1; · subst hm1; norm_num; nlinarith
        · have hm2 : 2 ≤ m := (by omega); have hih := ih hm2; have hlin : (1 : ℝ) + (m : ℝ) * η ≤ (1 + η) ^ m := (by have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ η) m; linarith); rw [pow_succ (1 + η) m]; have h1 : (1 + η) ^ m * (1 + η) = (1 + η) ^ m + (1 + η) ^ m * η := (by ring); rw [h1]; have hcast : (((m + 1) * m : ℕ) : ℝ) / 2 = ((m * (m - 1) : ℕ) : ℝ) / 2 + (m : ℝ) := (by rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m)]; push_cast; ring)
          have : (((m + 1) * (m + 1 - 1) : ℕ) : ℝ) / 2 * η ^ 2 = ((m * (m - 1) : ℕ) : ℝ) / 2 * η ^ 2 + (m : ℝ) * η ^ 2 := (by simp only [Nat.add_sub_cancel]; rw [hcast]; ring); rw [this]; nlinarith
    have hn_ge : (N1 : ℝ) + 2 ≤ (n : ℝ) := (by exact_mod_cast le_trans (le_max_right 2 (N1 + 2)) hn); have hK_le : K * (n : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) / 2 * η ^ 2 := (by rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; have hN1' := (div_lt_iff₀ (sq_pos_of_pos hη_pos)).mp hN1; have h1 : 2 * K ≤ ((n : ℝ) - 1) * η ^ 2 := (by nlinarith); nlinarith [Nat.cast_nonneg (α := ℝ) n])
    have hα_eq : (1 + η) ^ n = (q : ℝ) ^ ((ε / 2) * (n : ℝ)) := (by have : 1 + η = α := (by dsimp only [η]; ring); rw [this, ← Real.rpow_natCast α n]; dsimp only [α]; rw [← Real.rpow_mul (le_of_lt hq0)]); exact le_trans hK_le (hα_eq ▸ hpow_ge n hn2)
  calc 16 * (n : ℝ) * (q : ℝ) ^ 8 * C ^ ω
      ≤ 16 * (n : ℝ) * (q : ℝ) ^ 8 * (C ^ (q ^ k) * (q : ℝ) ^ ((ε / 2) * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hC_pow (by positivity)
    _ = (K * (n : ℝ)) * (q : ℝ) ^ ((ε / 2) * (n : ℝ)) := by dsimp only [K]; ring
    _ ≤ (q : ℝ) ^ ((ε / 2) * (n : ℝ)) * (q : ℝ) ^ ((ε / 2) * (n : ℝ)) := mul_le_mul_of_nonneg_right hbern (by positivity)
    _ = (q : ℝ) ^ (ε * (n : ℝ)) := by rw [← Real.rpow_add hq0]; congr 1; ring
/-- Generic char-3 Frobenius-3 combination `F0^3 + X * F1^3 + X^2 * F2^3`. -/
def f3CombineFq {Fq : Type*} [CommRing Fq] (F0 F1 F2 : Fq[X]) : Fq[X] := F0 ^ 3 + X * F1 ^ 3 + X ^ 2 * F2 ^ 3
/-- Generic char-3 derivative polynomial `F1^3 - X * F2^3`. -/
def FprimeFq {Fq : Type*} [CommRing Fq] (F1 F2 : Fq[X]) : Fq[X] := F1 ^ 3 - X * F2 ^ 3
/-- Generic char-3 `A0` polynomial `F0^3 - X^2 * F2^3`. -/
def A0Fq {Fq : Type*} [CommRing Fq] (F0 F2 : Fq[X]) : Fq[X] := F0 ^ 3 - X ^ 2 * F2 ^ 3
lemma char3_poly_three {Fq : Type*} [CommRing Fq] [CharP Fq 3] : (3 : Fq[X]) = 0 := by have : (3 : Fq[X]) = C ((3 : ℕ) : Fq) := (by rw [map_natCast]; norm_num); rw [this, CharP.cast_eq_zero Fq 3, map_zero]
lemma char3_poly_two {Fq : Type*} [CommRing Fq] [CharP Fq 3] : (2 : Fq[X]) = -1 := by have h3 := char3_poly_three (Fq := Fq); linear_combination h3
lemma char3_add_cube {Fq : Type*} [CommRing Fq] [CharP Fq 3] (f g : Fq[X]) : (f + g) ^ 3 = f ^ 3 + g ^ 3 := by rw [show (f + g) ^ 3 = f ^ 3 + g ^ 3 + 3 * (f ^ 2 * g + f * g ^ 2) by ring, char3_poly_three, zero_mul, add_zero]
lemma char3_sub_cube {Fq : Type*} [CommRing Fq] [CharP Fq 3] (f g : Fq[X]) : (f - g) ^ 3 = f ^ 3 - g ^ 3 := by rw [show (f - g) ^ 3 = f ^ 3 - g ^ 3 + 3 * (f * g ^ 2 - f ^ 2 * g) by ring, char3_poly_three, zero_mul, add_zero]
lemma char3_deriv_cube {Fq : Type*} [CommRing Fq] [CharP Fq 3] (f : Fq[X]) : derivative (f ^ 3) = 0 := by rw [derivative_pow]; simp only [Nat.cast_ofNat]; rw [show C (3 : Fq) = (3 : Fq[X]) from map_ofNat C 3, char3_poly_three, zero_mul, zero_mul]
lemma deriv_f3CombineFq {Fq : Type*} [CommRing Fq] [CharP Fq 3] (F0 F1 F2 : Fq[X]) : derivative (f3CombineFq F0 F1 F2) = FprimeFq F1 F2 := by unfold f3CombineFq FprimeFq; rw [derivative_add, derivative_add, char3_deriv_cube, derivative_mul, derivative_X, char3_deriv_cube, derivative_mul, derivative_pow, derivative_X, char3_deriv_cube, zero_add, one_mul, mul_zero, add_zero, mul_zero, add_zero]; simp only [Nat.cast_ofNat, mul_one]; rw [show C (2 : Fq) = (2 : Fq[X]) from map_ofNat C 2, char3_poly_two]; ring
lemma FprimeFq_dvd_sub_A0Fq {Fq : Type*} [CommRing Fq] [CharP Fq 3] (F0 F1 F2 : Fq[X]) : FprimeFq F1 F2 ∣ f3CombineFq F0 F1 F2 - A0Fq F0 F2 := ⟨X, by unfold f3CombineFq A0Fq FprimeFq; rw [show F0 ^ 3 + X * F1 ^ 3 + X ^ 2 * F2 ^ 3 - (F0 ^ 3 - X ^ 2 * F2 ^ 3) = X * F1 ^ 3 + 2 * (X ^ 2 * F2 ^ 3) by ring, char3_poly_two]; ring⟩
lemma miraculous_squarefree_FprimeFq {Fq : Type*} [Field Fq] [CharP Fq 3] {F1 F2 : Fq[X]} (hcop : IsCoprime F1 F2) : Squarefree (FprimeFq F1 F2) := by
  have hd : derivative (FprimeFq F1 F2) = -(F2 ^ 3) := (by unfold FprimeFq; rw [derivative_sub, char3_deriv_cube, derivative_mul, derivative_X, char3_deriv_cube]; ring); have hcop_d : IsCoprime (FprimeFq F1 F2) (derivative (FprimeFq F1 F2)) := (by rw [hd]; apply IsCoprime.neg_right; apply IsCoprime.pow_right; rcases hcop.pow_left (m := 3) with ⟨u, v, huv⟩; exact ⟨u, v + u * X * F2 ^ 2, by unfold FprimeFq; linear_combination huv⟩); exact Polynomial.Separable.squarefree hcop_d
lemma prod_toFinset_normalize_of_squarefree {Fq : Type*} [Field Fq] [DecidableEq Fq] {M : Fq[X]} (hM0 : M ≠ 0) (hMsf : Squarefree M) : ∏ P ∈ (normalizedFactors M).toFinset, P = normalize M := by
  change ((normalizedFactors M).toFinset.val.map id).prod = normalize M; rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (nodup_normalizedFactors_of_squarefree_gen hM0 hMsf), Multiset.map_id]
  exact monic_eq_of_associated_gen (by
    have haux : ∀ s : Multiset Fq[X], (∀ P ∈ s, P.Monic) → s.prod.Monic := fun s hs => (by induction s using Multiset.induction_on with | empty => exact monic_one | cons a t ih => rw [Multiset.prod_cons]; exact (hs a (Multiset.mem_cons_self a t)).mul (ih fun P hP => hs P (Multiset.mem_cons_of_mem hP)))
    exact haux _ fun _ hP => monic_of_mem_normalizedFactors_gen hP) (Polynomial.monic_normalize hM0)
    ((prod_normalizedFactors hM0).trans (normalize_associated M).symm)
lemma exists_frob_cbrt_mod_char3 {Fq : Type*} [Field Fq] [DecidableEq Fq] [Fintype Fq] [CharP Fq 3] {M : Fq[X]} (hMsf : Squarefree M) (hM0 : M ≠ 0) (C_poly : Fq[X]) : ∃ Γ : Fq[X], M ∣ Γ ^ 3 - C_poly := by
  set d := M.natDegree; let toP : (Fin d → Fq) → Fq[X] := fun c => ∑ i : Fin d, C (c i) * X ^ i.1; let f : (Fin d → Fq) → (Fin d → Fq) := fun c i => ((toP c) ^ 3 % M).coeff i.1; have hdeg_mod : ∀ A : Fq[X], (A % M).degree < (d : WithBot ℕ) := fun A => (by rw [← Polynomial.degree_eq_natDegree hM0]; exact EuclideanDomain.mod_lt A hM0)
  have hmod_ext : ∀ A B : Fq[X], (∀ i : Fin d, (A % M).coeff i.1 = (B % M).coeff i.1) → A % M = B % M := fun A B h => by
    ext k; by_cases hk : k < d; · exact h ⟨k, hk⟩
    have hle : (d : WithBot ℕ) ≤ (k : WithBot ℕ) := WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hk); rw [Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (hdeg_mod A) hle), Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (hdeg_mod B) hle)]
  have hdeg_toP : ∀ c : Fin d → Fq, (toP c).degree < (d : WithBot ℕ) := fun c => lt_of_le_of_lt (degree_sum_le _ _) ((Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun i _ => lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (WithBot.coe_lt_coe.mpr i.2))
  have hf_inj : Function.Injective f := fun c1 c2 h => by
    have hdvd3 : M ∣ (toP c1 - toP c2) ^ 3 := (by rw [char3_sub_cube]; exact ⟨(toP c1) ^ 3 / M - (toP c2) ^ 3 / M, by linear_combination -(EuclideanDomain.div_add_mod ((toP c1) ^ 3) M - EuclideanDomain.div_add_mod ((toP c2) ^ 3) M) + hmod_ext _ _ (congrFun h)⟩)
    have hdvd1 : M ∣ toP c1 - toP c2 := by
      let S := (normalizedFactors M).toFinset
      have haux : ∀ T : Finset Fq[X], T ⊆ S → (∏ P ∈ T, P) ∣ toP c1 - toP c2 := fun T => by
        induction T using Finset.induction_on with
        | empty => intro _; simp
        | insert P T' hPT' ih =>
          intro hsub; rw [Finset.prod_insert hPT']; have hPi := irreducible_of_normalized_factor P (Multiset.mem_toFinset.mp (hsub (Finset.mem_insert_self P T'))); have hPm := monic_of_mem_normalizedFactors_gen (Multiset.mem_toFinset.mp (hsub (Finset.mem_insert_self P T')))
          have hcop : IsCoprime P (∏ Q ∈ T', Q) := IsCoprime.prod_right fun Q hQT' =>
            isCoprime_of_distinct_monic_irred hPm hPi
              (monic_of_mem_normalizedFactors_gen (Multiset.mem_toFinset.mp (hsub (Finset.mem_insert_of_mem hQT'))))
              (irreducible_of_normalized_factor Q (Multiset.mem_toFinset.mp (hsub (Finset.mem_insert_of_mem hQT'))))
              (fun h => hPT' (h ▸ hQT'))
          exact hcop.mul_dvd (hPi.prime.dvd_of_dvd_pow (dvd_trans (dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp (hsub (Finset.mem_insert_self P T')))) hdvd3))
            (ih (Finset.Subset.trans (Finset.subset_insert P T') hsub))
      exact dvd_trans (normalize_associated M).symm.dvd (prod_toFinset_normalize_of_squarefree hM0 hMsf ▸ haux S (Finset.Subset.refl S))
    have hzero : toP c1 - toP c2 = 0 := (by by_contra hne; have hle := natDegree_le_of_dvd hdvd1 hne; have hlt := lt_of_le_of_lt (degree_sub_le _ _) (max_lt (hdeg_toP c1) (hdeg_toP c2)); rw [degree_eq_natDegree hne] at hlt; have : (toP c1 - toP c2).natDegree < d := WithBot.coe_lt_coe.mp hlt; omega); funext i; have hci : (toP c1).coeff i.1 = (toP c2).coeff i.1 := sub_eq_zero.mp (by rw [← coeff_sub, hzero, coeff_zero])
    have hc : ∀ c : Fin d → Fq, (toP c).coeff i.1 = c i := fun c => by
      change (Polynomial.lcoeff Fq i.1) (∑ j : Fin d, C (c j) * X ^ j.1) = c i; rw [map_sum, Finset.sum_eq_single i]
      · simp [Polynomial.lcoeff]
      · intro j _ hj; simp [Polynomial.lcoeff, coeff_X_pow, show i.1 ≠ j.1 from fun h => hj (Fin.ext h.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    rwa [hc c1, hc c2] at hci
  obtain ⟨c, hc⟩ := Finite.surjective_of_injective hf_inj (fun i => (C_poly % M).coeff i.1); exact ⟨toP c, (toP c) ^ 3 / M - C_poly / M, by linear_combination -(EuclideanDomain.div_add_mod ((toP c) ^ 3) M - EuclideanDomain.div_add_mod C_poly M) + hmod_ext _ _ (congrFun hc)⟩
lemma quadPolyChar_odd_even_ie {Fq : Type*} [Field Fq] [DecidableEq Fq] [Fintype Fq] {M G Γ0 : Fq[X]} (hM0 : M ≠ 0) (hSev_G : ∀ P ∈ (normalizedFactors M).toFinset.filter (fun P => Even ((normalizedFactors M).count P)), P.Monic ∧ Irreducible P ∧ P ∣ G) : let nf := normalizedFactors M
    let S_odd := nf.toFinset.filter fun P => Odd (nf.count P); let S_even := nf.toFinset.filter fun P => Even (nf.count P); let M_sf := ∏ P ∈ S_odd, P
    M_sf.Monic ∧ Squarefree M_sf ∧
    ∀ F0 : Fq[X], quadPolyChar (F0 - G * Γ0) M = ∑ U ∈ S_even.powerset, (-1 : ℤ) ^ U.card * (if (∏ P ∈ U, P) ∣ F0 then quadPolyChar (F0 - G * Γ0) M_sf else 0) := by
  intro nf S_odd S_even M_sf; have hPm_S : ∀ P ∈ nf.toFinset, P.Monic ∧ Irreducible P := fun P hP => ⟨monic_of_mem_normalizedFactors_gen (Multiset.mem_toFinset.mp hP), irreducible_of_normalized_factor P (Multiset.mem_toFinset.mp hP)⟩
  have hprod_msf : ∀ T ⊆ nf.toFinset, (∏ P ∈ T, P).Monic ∧ Squarefree (∏ P ∈ T, P) := fun T hT => by
    induction T using Finset.induction_on with
    | empty => simp [monic_one]
    | insert P T' hPT' ih =>
      have hih := ih (Finset.Subset.trans (Finset.subset_insert P T') hT); have hP := hPm_S P (hT (Finset.mem_insert_self P T'))
      have hcop : IsCoprime P (∏ Q ∈ T', Q) := IsCoprime.prod_right fun Q hQT' =>
        isCoprime_of_distinct_monic_irred hP.1 hP.2 (hPm_S Q (hT (Finset.mem_insert_of_mem hQT'))).1
          (hPm_S Q (hT (Finset.mem_insert_of_mem hQT'))).2 (fun h => hPT' (h ▸ hQT'))
      rw [Finset.prod_insert hPT']; exact ⟨hP.1.mul hih.1, squarefree_mul_iff.mpr ⟨hcop.isRelPrime, hP.2.squarefree, hih.2⟩⟩
  have hM := hprod_msf S_odd (Finset.filter_subset _ _); refine ⟨hM.1, hM.2, fun F0 => ?_⟩; let A := F0 - G * Γ0; let chi : Fq[X] → ℤ := fun P => if hPi : Irreducible P then let _ : Fact (Irreducible P) := ⟨hPi⟩; UniversalWeil.quadChar (AdjoinRoot.mk P A) else 0
  have hnf_prod : quadPolyChar A M = ∏ P ∈ nf.toFinset, (chi P) ^ (nf.count P) := by
    unfold quadPolyChar; simp only [hM0, ↓reduceIte]; change (nf.map chi).prod = ∏ P ∈ nf.toFinset, (chi P) ^ (nf.count P); clear * -; induction nf using Multiset.induction_on with
    | empty => simp
    | cons P t ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.toFinset_cons]; by_cases hPt : P ∈ t.toFinset
      · rw [Finset.insert_eq_of_mem hPt, ← Finset.mul_prod_erase _ _ hPt, ← Finset.mul_prod_erase _ _ hPt, Multiset.count_cons_self, pow_succ', mul_assoc]; congr 1; congr 1; exact Finset.prod_congr rfl fun Q hQ => by rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hQ).1]
      · rw [Finset.prod_insert hPt, Multiset.count_cons_self, Multiset.count_eq_zero.mpr (fun h => hPt (Multiset.mem_toFinset.mpr h)), zero_add, pow_one]; congr 1; exact Finset.prod_congr rfl fun Q hQ => by rw [Multiset.count_cons_of_ne (by rintro rfl; exact hPt hQ)]
  have hMsf_prod : quadPolyChar A M_sf = ∏ P ∈ S_odd, chi P := by
    rw [quadPolyChar_prod_factors_squarefree hM.1 hM.2]
    have htoF : (normalizedFactors M_sf).toFinset = S_odd := by
      ext P; rw [Multiset.mem_toFinset]; constructor
      · intro hP; have hPi := irreducible_of_normalized_factor P hP; have hPm := monic_of_mem_normalizedFactors_gen hP; obtain ⟨Q, hQS, hPQ⟩ := hPi.prime.exists_mem_finset_dvd (dvd_of_mem_normalizedFactors hP); have hQ := hPm_S Q (Finset.mem_filter.mp hQS).1
        have hassoc : Associated P Q := by
          rcases hPQ with ⟨r, hr⟩; rcases hQ.2.isUnit_or_isUnit hr with hPu | hru; · exact absurd hPu hPi.not_isUnit
          · exact ⟨hru.unit, by simpa using hr.symm⟩
        rwa [monic_eq_of_associated_gen hPm hQ.1 hassoc]
      · intro hP; have hPinfo := hPm_S P (Finset.mem_filter.mp hP).1; obtain ⟨Q, hQnf, hPQ⟩ := exists_mem_normalizedFactors_of_dvd hM.1.ne_zero hPinfo.2 (Finset.dvd_prod_of_mem _ hP); rwa [monic_eq_of_associated_gen hPinfo.1 (monic_of_mem_normalizedFactors_gen hQnf) hPQ]
    rw [htoF]
  have hS_disj : Disjoint S_even S_odd := Finset.disjoint_left.mpr fun P h1 h2 => Nat.not_odd_iff_even.mpr (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hS_union : S_even ∪ S_odd = nf.toFinset := by
    ext P; simp only [S_even, S_odd, Finset.mem_union, Finset.mem_filter]; constructor; · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; rcases Nat.even_or_odd (nf.count P) with he | ho
      · exact Or.inl ⟨h, he⟩
      · exact Or.inr ⟨h, ho⟩
  have hchar_split : quadPolyChar A M = (∏ P ∈ S_even, if P ∣ A then (0 : ℤ) else 1) * quadPolyChar A M_sf := by
    rw [hnf_prod, ← hS_union, Finset.prod_union hS_disj, hMsf_prod]; congr 1
    · refine Finset.prod_congr rfl fun P hP => ?_; rcases Finset.mem_filter.mp hP with ⟨hPS, ⟨t, ht⟩⟩; have hpos : 0 < nf.count P := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hPS); have hPi := (hPm_S P hPS).2; have ht0 : t ≠ 0 := (by omega); dsimp only [chi]; simp only [hPi, ↓reduceDIte]; have : Fact (Irreducible P) := ⟨hPi⟩; rw [show nf.count P = 2 * t by omega, pow_mul]; by_cases hPA : P ∣ A
      · simp [hPA, AdjoinRoot.mk_eq_zero.mpr hPA, UniversalWeil.quadChar, zero_pow ht0]
      · have hnz : AdjoinRoot.mk P A ≠ 0 := fun h => hPA (AdjoinRoot.mk_eq_zero.mp h); simp only [hPA, ↓reduceIte]; unfold UniversalWeil.quadChar; simp only [hnz, ↓reduceIte]; split_ifs <;> norm_num
    · refine Finset.prod_congr rfl fun P hP => ?_; rcases Finset.mem_filter.mp hP with ⟨hPS, ⟨t, ht⟩⟩; have hPi := (hPm_S P hPS).2; dsimp only [chi]; simp only [hPi, ↓reduceDIte]; have : Fact (Irreducible P) := ⟨hPi⟩; rw [ht, pow_succ, pow_mul]; unfold UniversalWeil.quadChar; split_ifs <;> norm_num
  rw [hchar_split]
  have hie : (∏ P ∈ S_even, if P ∣ A then (0 : ℤ) else 1) = ∑ U ∈ S_even.powerset, (-1 : ℤ) ^ U.card * (if (∏ P ∈ U, P) ∣ F0 then 1 else 0) := by
    have h1 : ∀ P ∈ S_even, (if P ∣ A then (0 : ℤ) else 1) = (-(if P ∣ F0 then (1 : ℤ) else 0)) + 1 := fun P hP => by have hPG := (hSev_G P hP).2.2; have hiff : P ∣ A ↔ P ∣ F0 := ⟨fun h => by simpa [A, sub_add_cancel] using dvd_add h (dvd_mul_of_dvd_left hPG Γ0), fun h => dvd_sub h (dvd_mul_of_dvd_left hPG Γ0)⟩; rw [hiff]; split_ifs <;> norm_num
    rw [Finset.prod_congr rfl h1, Finset.prod_add]; refine Finset.sum_congr rfl fun U hU => ?_; simp only [Finset.prod_const_one, mul_one, Finset.prod_neg]; congr 1
    have hprod_ind : ∀ T ⊆ S_even, (∏ P ∈ T, if P ∣ F0 then (1 : ℤ) else 0) = if (∏ P ∈ T, P) ∣ F0 then 1 else 0 := fun T => by
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | insert P T' hPT' ih =>
        intro hsub; rw [Finset.prod_insert hPT', Finset.prod_insert hPT', ih (Finset.Subset.trans (Finset.subset_insert P T') hsub)]; have hP := hSev_G P (hsub (Finset.mem_insert_self P T'))
        have hcop : IsCoprime P (∏ Q ∈ T', Q) := IsCoprime.prod_right fun Q hQT' =>
          isCoprime_of_distinct_monic_irred hP.1 hP.2.1 (hSev_G Q (hsub (Finset.mem_insert_of_mem hQT'))).1
            (hSev_G Q (hsub (Finset.mem_insert_of_mem hQT'))).2.1 (fun h => hPT' (h ▸ hQT'))
        by_cases h1' : P ∣ F0 <;> by_cases h2' : (∏ Q ∈ T', Q) ∣ F0; · simp [h1', h2', hcop.mul_dvd h1' h2']
        · simp [h1', h2', show ¬ (P * ∏ Q ∈ T', Q ∣ F0) from fun h => h2' (dvd_trans (dvd_mul_left _ _) h)]
        · simp [h1', h2', show ¬ (P * ∏ Q ∈ T', Q ∣ F0) from fun h => h1' (dvd_trans (dvd_mul_right _ _) h)]
        · simp [h1', h2', show ¬ (P * ∏ Q ∈ T', Q ∣ F0) from fun h => h1' (dvd_trans (dvd_mul_right _ _) h)]
    exact hprod_ind U (Finset.mem_powerset.mp hU)
  rw [hie, Finset.sum_mul]; refine Finset.sum_congr rfl fun U _ => by split_ifs <;> ring
lemma f0_fiber_general_decomp {Fq : Type*} [Field Fq] [DecidableEq Fq] [Fintype Fq] [CharP Fq 3] (h2 : (2 : Fq) ≠ 0) {F1 F2 : Fq[X]} (hFp0 : FprimeFq F1 F2 ≠ 0) : let G := normalize (EuclideanDomain.gcd F1 F2)
    ∃ (M_sf : Fq[X]) (S_even : Finset Fq[X]) (Γ0 : Fq[X]), M_sf.Monic ∧ Squarefree M_sf ∧ M_sf.natDegree ≤ (FprimeFq F1 F2).natDegree ∧ (FprimeFq F1 F2).natDegree ≤ M_sf.natDegree + 4 * G.natDegree ∧ (∀ P ∈ S_even, P.Monic ∧ Irreducible P ∧ P ∣ G) ∧ (∀ U ⊆ S_even, (∏ P ∈ U, P).Monic ∧ (∏ P ∈ U, P) ∣ G ∧ (∏ P ∈ U, P).natDegree ≤ G.natDegree) ∧ (∀ F0 : Fq[X], quadPolyChar (A0Fq F0 F2) (FprimeFq F1 F2) = ∑ U ∈ S_even.powerset, (-1 : ℤ) ^ U.card * (if (∏ P ∈ U, P) ∣ F0 then quadPolyChar (F0 - G * Γ0) M_sf else 0)) := by
  intro G; have hG0 : G ≠ 0 := fun hz => (by have h0 := EuclideanDomain.gcd_eq_zero_iff.mp (normalize_eq_zero.mp hz); exact hFp0 (by unfold FprimeFq; simp [h0.1, h0.2])); rcases dvd_trans (normalize_associated _).dvd (EuclideanDomain.gcd_dvd_left F1 F2) with ⟨f1, hf1⟩; rcases dvd_trans (normalize_associated _).dvd (EuclideanDomain.gcd_dvd_right F1 F2) with ⟨f2, hf2⟩
  have hcop_f : IsCoprime f1 f2 := by
    rcases (normalize_associated (EuclideanDomain.gcd F1 F2)).symm with ⟨u, hu⟩; have hbez : EuclideanDomain.gcdA F1 F2 * F1 + EuclideanDomain.gcdB F1 F2 * F2 = EuclideanDomain.gcd F1 F2 := (by rw [mul_comm _ F1, mul_comm _ F2]; exact (EuclideanDomain.gcd_eq_gcd_ab F1 F2).symm); refine ⟨EuclideanDomain.gcdA F1 F2 * (u : Fq[X]), EuclideanDomain.gcdB F1 F2 * (u : Fq[X]), mul_left_cancel₀ hG0 ?_⟩
    calc G * (EuclideanDomain.gcdA F1 F2 * (u : Fq[X]) * f1 + EuclideanDomain.gcdB F1 F2 * (u : Fq[X]) * f2)
        = (u : Fq[X]) * (EuclideanDomain.gcdA F1 F2 * (G * f1) + EuclideanDomain.gcdB F1 F2 * (G * f2)) := (by ring)
      _ = (u : Fq[X]) * EuclideanDomain.gcd F1 F2 := by rw [← hf1, ← hf2, hbez]
      _ = G * 1 := by rw [mul_comm, hu, mul_one]
  have hf1' : F1 = G * f1 := hf1; have hf2' : F2 = G * f2 := hf2; have hFp_eq : FprimeFq F1 F2 = G ^ 3 * FprimeFq f1 f2 := (by unfold FprimeFq; (conv_lhs => rw [hf1', hf2']); ring); have hFpf_sf : Squarefree (FprimeFq f1 f2) := miraculous_squarefree_FprimeFq hcop_f; have hFpf0 : FprimeFq f1 f2 ≠ 0 := fun hz => hFp0 (by rw [hFp_eq, hz, mul_zero]); obtain ⟨Γ0, hΓ0⟩ := exists_frob_cbrt_mod_char3 hFpf_sf hFpf0 (X ^ 2 * f2 ^ 3)
  have hlin_all : ∀ F0 : Fq[X], quadPolyChar (A0Fq F0 F2) (FprimeFq F1 F2) = quadPolyChar (F0 - G * Γ0) (FprimeFq F1 F2) := fun F0 => by
    have hdiff : A0Fq F0 F2 - (F0 - G * Γ0) ^ 3 = G ^ 3 * (Γ0 ^ 3 - X ^ 2 * f2 ^ 3) := (by unfold A0Fq; rw [char3_sub_cube, hf2]; ring); have h1 : quadPolyChar (A0Fq F0 F2) (G ^ 3) = quadPolyChar (F0 - G * Γ0) (G ^ 3) := (by rw [← quadPolyChar_cube h2 (F0 - G * Γ0)]; exact quadPolyChar_congr (hdiff ▸ dvd_mul_right _ _)); have h2' : quadPolyChar (A0Fq F0 F2) (FprimeFq f1 f2) = quadPolyChar (F0 - G * Γ0) (FprimeFq f1 f2) := (by rw [← quadPolyChar_cube h2 (F0 - G * Γ0)]; exact quadPolyChar_congr (hdiff ▸ dvd_mul_of_dvd_right hΓ0 _))
    rw [hFp_eq, quadPolyChar_mul_right (pow_ne_zero 3 hG0) hFpf0, h1, h2', ← quadPolyChar_mul_right (pow_ne_zero 3 hG0) hFpf0]
  let nf := normalizedFactors (FprimeFq F1 F2); let S := nf.toFinset; let S_odd := S.filter fun P => Odd (nf.count P); let S_even := S.filter fun P => Even (nf.count P); let M_sf := ∏ P ∈ S_odd, P
  have hSev_G : ∀ P ∈ S_even, P.Monic ∧ Irreducible P ∧ P ∣ G := fun P hP => by
    rcases Finset.mem_filter.mp hP with ⟨hPS, ⟨t, ht⟩⟩; have hpos : 0 < nf.count P := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hPS); have hPi := irreducible_of_normalized_factor P (Multiset.mem_toFinset.mp hPS); have hPm := monic_of_mem_normalizedFactors_gen (Multiset.mem_toFinset.mp hPS); have hnf_eq : nf = normalizedFactors (G ^ 3) + normalizedFactors (FprimeFq f1 f2) := (by dsimp only [nf]; rw [hFp_eq, normalizedFactors_mul (pow_ne_zero 3 hG0) hFpf0])
    have hcf_le : (normalizedFactors (FprimeFq f1 f2)).count P ≤ 1 := Multiset.nodup_iff_count_le_one.mp (nodup_normalizedFactors_of_squarefree_gen hFpf0 hFpf_sf) P; have hcG_pos : 0 < (normalizedFactors (G ^ 3)).count P := (by rw [hnf_eq, Multiset.count_add] at ht hpos; omega); exact ⟨hPm, hPi, hPi.prime.dvd_of_dvd_pow (dvd_of_mem_normalizedFactors (Multiset.count_pos.mp hcG_pos))⟩
  obtain ⟨hMm, hMsf, hIE⟩ := quadPolyChar_odd_even_ie (Γ0 := Γ0) hFp0 hSev_G
  have hU_props : ∀ U ⊆ S_even, (∏ P ∈ U, P).Monic ∧ (∏ P ∈ U, P) ∣ G ∧ (∏ P ∈ U, P).natDegree ≤ G.natDegree := fun U hU => by
    have haux : ∀ T ⊆ S_even, (∏ P ∈ T, P).Monic ∧ (∏ P ∈ T, P) ∣ G := fun T => by
      induction T using Finset.induction_on with
      | empty => intro _; exact ⟨monic_one, one_dvd G⟩
      | insert P T' hPT' ih =>
        intro hsub; have hih := ih (Finset.Subset.trans (Finset.subset_insert P T') hsub); have hP := hSev_G P (hsub (Finset.mem_insert_self P T'))
        have hcop : IsCoprime P (∏ Q ∈ T', Q) := IsCoprime.prod_right fun Q hQT' =>
          isCoprime_of_distinct_monic_irred hP.1 hP.2.1 (hSev_G Q (hsub (Finset.mem_insert_of_mem hQT'))).1
            (hSev_G Q (hsub (Finset.mem_insert_of_mem hQT'))).2.1 (fun h => hPT' (h ▸ hQT'))
        rw [Finset.prod_insert hPT']; exact ⟨hP.1.mul hih.1, hcop.mul_dvd hP.2.2 hih.2⟩
    have h1 := haux U hU; exact ⟨h1.1, h1.2, Polynomial.natDegree_le_of_dvd h1.2 hG0⟩
  have hMsf_le : M_sf.natDegree ≤ (FprimeFq F1 F2).natDegree := by
    have haux : ∀ T ⊆ S, (∏ P ∈ T, P) ∣ FprimeFq F1 F2 := fun T => by
      induction T using Finset.induction_on with
      | empty => intro _; exact one_dvd _
      | insert P T' hPT' ih =>
        intro hsub; rw [Finset.prod_insert hPT']; have hPm := monic_of_mem_normalizedFactors_gen (Multiset.mem_toFinset.mp (hsub (Finset.mem_insert_self P T'))); have hPi := irreducible_of_normalized_factor P (Multiset.mem_toFinset.mp (hsub (Finset.mem_insert_self P T')))
        have hcop : IsCoprime P (∏ Q ∈ T', Q) := IsCoprime.prod_right fun Q hQT' =>
          isCoprime_of_distinct_monic_irred hPm hPi
            (monic_of_mem_normalizedFactors_gen (Multiset.mem_toFinset.mp (hsub (Finset.mem_insert_of_mem hQT'))))
            (irreducible_of_normalized_factor Q (Multiset.mem_toFinset.mp (hsub (Finset.mem_insert_of_mem hQT'))))
            (fun h => hPT' (h ▸ hQT'))
        exact hcop.mul_dvd (dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp (hsub (Finset.mem_insert_self P T'))))
          (ih (Finset.Subset.trans (Finset.subset_insert P T') hsub))
    exact Polynomial.natDegree_le_of_dvd (haux S_odd (Finset.filter_subset _ _)) hFp0
  have hMsf_ge : (FprimeFq F1 F2).natDegree ≤ M_sf.natDegree + 4 * G.natDegree := by
    have hFpf_dvd : FprimeFq f1 f2 ∣ M_sf * G := by
      let Sf := (normalizedFactors (FprimeFq f1 f2)).toFinset
      have haux : ∀ T ⊆ Sf, (∏ P ∈ T, P) ∣ M_sf * G := fun T => by
        induction T using Finset.induction_on with
        | empty => intro _; exact one_dvd _
        | insert P T' hPT' ih =>
          intro hsub; rw [Finset.prod_insert hPT']; have hPSf := hsub (Finset.mem_insert_self P T'); have hPi := irreducible_of_normalized_factor P (Multiset.mem_toFinset.mp hPSf); have hPm := monic_of_mem_normalizedFactors_gen (Multiset.mem_toFinset.mp hPSf)
          have hcop : IsCoprime P (∏ Q ∈ T', Q) := IsCoprime.prod_right fun Q hQT' =>
            isCoprime_of_distinct_monic_irred hPm hPi
              (monic_of_mem_normalizedFactors_gen (Multiset.mem_toFinset.mp (hsub (Finset.mem_insert_of_mem hQT'))))
              (irreducible_of_normalized_factor Q (Multiset.mem_toFinset.mp (hsub (Finset.mem_insert_of_mem hQT'))))
              (fun h => hPT' (h ▸ hQT'))
          have hPdvd : P ∣ M_sf * G := by
            by_cases hPG : P ∣ G; · exact dvd_mul_of_dvd_right hPG M_sf
            have hnf_eq : nf = normalizedFactors (G ^ 3) + normalizedFactors (FprimeFq f1 f2) := (by dsimp only [nf]; rw [hFp_eq, normalizedFactors_mul (pow_ne_zero 3 hG0) hFpf0]); have hcG0 : (normalizedFactors (G ^ 3)).count P = 0 := Multiset.count_eq_zero.mpr fun hmem => hPG (hPi.prime.dvd_of_dvd_pow (dvd_of_mem_normalizedFactors hmem))
            have hcf1 : (normalizedFactors (FprimeFq f1 f2)).count P = 1 := (by have hle := Multiset.nodup_iff_count_le_one.mp (nodup_normalizedFactors_of_squarefree_gen hFpf0 hFpf_sf) P; have hpos := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hPSf); omega); have hPodd : P ∈ S_odd := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by rw [hnf_eq, Multiset.count_add, hcG0, hcf1]; omega)), by rw [hnf_eq, Multiset.count_add, hcG0, hcf1]; exact ⟨0, by omega⟩⟩; exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hPodd) G
          exact hcop.mul_dvd hPdvd (ih (Finset.Subset.trans (Finset.subset_insert P T') hsub))
      exact dvd_trans (normalize_associated _).symm.dvd (prod_toFinset_normalize_of_squarefree hFpf0 hFpf_sf ▸ haux Sf (Finset.Subset.refl Sf))
    have hdeg1 := Polynomial.natDegree_le_of_dvd hFpf_dvd (mul_ne_zero hMm.ne_zero hG0); rw [Polynomial.natDegree_mul hMm.ne_zero hG0] at hdeg1; rw [hFp_eq, Polynomial.natDegree_mul (pow_ne_zero 3 hG0) hFpf0, Polynomial.natDegree_pow]; dsimp only [M_sf, S_odd, S, nf] at hdeg1 ⊢; omega
  exact ⟨M_sf, S_even, Γ0, hMm, hMsf, hMsf_le, hMsf_ge, hSev_G, hU_props, fun F0 => by rw [hlin_all F0]; exact hIE F0⟩
lemma sum_polyBallFq_eq_monics {Fq : Type*} [Field Fq] [DecidableEq Fq] [Fintype Fq] (c Γ M : Fq[X]) (k : ℕ) : ∑ v ∈ polyBallFq c k, quadPolyChar (v + Γ) M = ∑ v ∈ monicsFinsetFq Fq k, quadPolyChar (v + (Γ + c - X ^ k)) M := by
  refine Finset.sum_bij (fun v _ => v - c + X ^ k) ?_ ?_ ?_ ?_; · intro v hv; have hlt := mem_polyBallFq.mp hv; have hlt' : (v - c).degree < (X ^ k : Fq[X]).degree := (by rw [degree_eq_natDegree (monic_X_pow k).ne_zero, natDegree_X_pow]; exact hlt); exact mem_monicsFinsetFq.mpr ⟨by rw [add_comm]; exact (monic_X_pow k).add_of_left hlt', by rw [add_comm, natDegree_add_eq_left_of_degree_lt hlt', natDegree_X_pow]⟩
  · intro v1 _ v2 _ h; linear_combination h
  · intro w hw; rcases mem_monicsFinsetFq.mp hw with ⟨hwm, hwd⟩; refine ⟨w - X ^ k + c, mem_polyBallFq.mpr ?_, by ring⟩; rw [show w - X ^ k + c - c = w - X ^ k by ring, Polynomial.degree_lt_iff_coeff_zero]; intro j hj; rw [coeff_sub, coeff_X_pow]; by_cases hjk : j = k
    · subst hjk; simp only [↓reduceIte]; rw [← hwd, hwm.coeff_natDegree, sub_self]
    · rw [ite_eq_right_iff.mpr (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sub_self]
  · intro v _; congr 1; ring
lemma coeff_cube_char3 {Fq : Type*} [CommRing Fq] [CharP Fq 3] (f : Fq[X]) (k : ℕ) : (f ^ 3).coeff k = if 3 ∣ k then (f.coeff (k / 3)) ^ 3 else 0 := by
  induction f using Polynomial.induction_on' with
  | add p1 p2 hp1 hp2 =>
    rw [char3_add_cube, coeff_add, hp1, hp2, coeff_add]; by_cases h3 : 3 ∣ k
    · simp only [h3, ↓reduceIte]; have h3q : (3 : Fq) = 0 := CharP.cast_eq_zero Fq 3
      linear_combination -(p1.coeff (k / 3) ^ 2 * p2.coeff (k / 3) + p1.coeff (k / 3) * p2.coeff (k / 3) ^ 2) * h3q
    · simp [h3]
  | monomial j c =>
    rw [monomial_pow, coeff_monomial, coeff_monomial]; by_cases hjk : j * 3 = k; · subst hjk; simp [Nat.mul_div_cancel j (by norm_num : 0 < 3)]
    · by_cases h3 : 3 ∣ k
      · rcases h3 with ⟨t, rfl⟩; have hjt : j ≠ t := fun h => hjk (by omega); simp [hjk, hjt, Nat.mul_div_cancel_left t (by norm_num : 0 < 3)]
      · simp [hjk, h3]
lemma coeff_f3CombineFq {Fq : Type*} [CommRing Fq] [CharP Fq 3] (F0 F1 F2 : Fq[X]) (k : ℕ) : (f3CombineFq F0 F1 F2).coeff k = if k % 3 = 0 then (F0.coeff (k / 3)) ^ 3 else if k % 3 = 1 then (F1.coeff (k / 3)) ^ 3 else (F2.coeff (k / 3)) ^ 3 := by
  unfold f3CombineFq; rw [coeff_add, coeff_add, coeff_cube_char3]
  have hX1 : (X * F1 ^ 3).coeff k = if k % 3 = 1 then (F1.coeff (k / 3)) ^ 3 else 0 := by
    cases k with
    | zero => simp
    | succ k =>
      rw [coeff_X_mul, coeff_cube_char3]; by_cases h1 : (k + 1) % 3 = 1; · have h3 : 3 ∣ k := (by omega); simp only [h1, h3, ↓reduceIte]; congr 2; omega
      · have h3 : ¬ 3 ∣ k := (by omega); simp [h1, h3]
  have hX2 : (X ^ 2 * F2 ^ 3).coeff k = if k % 3 = 2 then (F2.coeff (k / 3)) ^ 3 else 0 := by
    rw [coeff_X_pow_mul']; by_cases h2k : 2 ≤ k
    · simp only [h2k, ↓reduceIte]; rw [coeff_cube_char3]; by_cases hk2 : k % 3 = 2
      · have h3 : 3 ∣ k - 2 := (by omega); simp only [hk2, h3, ↓reduceIte]; congr 2; omega
      · have h3 : ¬ 3 ∣ k - 2 := (by omega); simp [hk2, h3]
    · have hk2 : k % 3 ≠ 2 := (by omega); simp [h2k, hk2]
  rw [hX1, hX2]; have hrem : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := (by omega); rcases hrem with h0 | h1 | h2; · simp [h0, show 3 ∣ k by omega]
  · simp [h1, show ¬ 3 ∣ k by omega]
  · simp [h2, show ¬ 3 ∣ k by omega]
lemma f3CombineFq_monics_bij {Fq : Type*} [Field Fq] [DecidableEq Fq] [Fintype Fq] [CharP Fq 3] (σ : Fq[X] × Fq[X] → ℤ) (n : ℕ) : let m := n / 3
    let V0 := if n % 3 = 0 then monicsFinsetFq Fq m else polyDegLTFinsetFq Fq (m + 1); let V1 := if n % 3 = 0 then polyDegLTFinsetFq Fq m else if n % 3 = 1 then monicsFinsetFq Fq m else polyDegLTFinsetFq Fq (m + 1); let V2 := if n % 3 = 2 then monicsFinsetFq Fq m else polyDegLTFinsetFq Fq m
    ∑ F ∈ monicsFinsetFq Fq n, (if derivative F = 0 then (0 : ℝ) else (σ (0, derivative F) : ℝ) * (quadPolyChar F (derivative F) : ℝ)) =
    ∑ p ∈ V1 ×ˢ V2, ∑ F0 ∈ V0, (if FprimeFq p.1 p.2 = 0 then (0 : ℝ) else (σ (0, FprimeFq p.1 p.2) : ℝ) * (quadPolyChar (A0Fq F0 p.2) (FprimeFq p.1 p.2) : ℝ)) := by
  intro m V0 V1 V2; obtain ⟨s_q, _, hq_pow⟩ := FiniteField.card Fq 3; have hcube_inj : ∀ a b : Fq, a ^ 3 = b ^ 3 → a = b := fun a b hab => (by have hinv : ∀ c : Fq, (c ^ 3) ^ (3 ^ ((s_q : ℕ) - 1)) = c := fun c => (by rw [← pow_mul, mul_comm 3, ← pow_succ, Nat.sub_add_cancel s_q.pos, ← hq_pow]; exact FiniteField.pow_card c); rw [← hinv a, ← hinv b, hab])
  have hcard_prod : (V1 ×ˢ V2).card * V0.card = (monicsFinsetFq Fq n).card := by
    rw [Finset.card_product, card_monicsFinsetFq]; dsimp only [V0, V1, V2]; have hrem : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := (by omega); rcases hrem with h0 | h1 | h2'; · simp only [h0, show (0 : ℕ) ≠ 2 by decide, ↓reduceIte, card_monicsFinsetFq, card_polyDegLTFinsetFq, ← pow_add]; congr 1; omega
    · simp only [h1, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, card_monicsFinsetFq, card_polyDegLTFinsetFq, ← pow_add]; congr 1; omega
    · simp only [h2', show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, card_monicsFinsetFq, card_polyDegLTFinsetFq, ← pow_add]; congr 1; omega
  have hmaps : ∀ p ∈ (V1 ×ˢ V2) ×ˢ V0, f3CombineFq p.2 p.1.1 p.1.2 ∈ monicsFinsetFq Fq n := fun ⟨⟨F1, F2⟩, F0⟩ hp => by
    rcases Finset.mem_product.mp hp with ⟨hp12, hF0⟩; rcases Finset.mem_product.mp hp12 with ⟨hF1, hF2⟩; apply mem_monicsFinsetFq.mpr
    have hmon_deg : ∀ {p : Fq[X]}, p.coeff n = 1 → (∀ k, n < k → p.coeff k = 0) → p.Monic ∧ p.natDegree = n := fun {p} hn1 hgt => by
      have hd : p.natDegree = n := le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hgt)
        (Polynomial.le_natDegree_of_ne_zero (by rw [hn1]; exact one_ne_zero))
      exact ⟨by rw [Monic, leadingCoeff, hd, hn1], hd⟩
    apply hmon_deg
    · rw [coeff_f3CombineFq]; have hrem : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := (by omega); rcases hrem with h0 | h1 | h2'
      · simp only [h0, ↓reduceIte]; simp only [V0, h0, ↓reduceIte] at hF0; rcases mem_monicsFinsetFq.mp hF0 with ⟨hm0, hd0⟩; rw [show n / 3 = m from rfl, ← hd0, hm0.coeff_natDegree, one_pow]
      · simp only [h1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; simp only [V1, h1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hF1; rcases mem_monicsFinsetFq.mp hF1 with ⟨hm1, hd1⟩; rw [show n / 3 = m from rfl, ← hd1, hm1.coeff_natDegree, one_pow]
      · simp only [h2', show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; simp only [V2, h2', ↓reduceIte] at hF2; rcases mem_monicsFinsetFq.mp hF2 with ⟨hm2, hd2⟩; rw [show n / 3 = m from rfl, ← hd2, hm2.coeff_natDegree, one_pow]
    · intro k hk; rw [coeff_f3CombineFq]; have hlt_c : ∀ {f : Fq[X]} {d i : ℕ}, f.degree < (d : WithBot ℕ) → d ≤ i → f.coeff i = 0 := fun hf hi => Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hf (WithBot.coe_le_coe.mpr hi)); have hle_c : ∀ {f : Fq[X]} {d i : ℕ}, f.natDegree = d → d < i → f.coeff i = 0 := fun hd hi => Polynomial.coeff_eq_zero_of_natDegree_lt (hd ▸ hi); have hrem : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := (by omega); rcases hrem with h0 | h1 | h2'
      · simp only [V0, V1, V2, h0, show (0 : ℕ) ≠ 2 by decide, ↓reduceIte] at hF0 hF1 hF2; split_ifs <;> [rw [hle_c (mem_monicsFinsetFq.mp hF0).2 (by omega), zero_pow (by norm_num)]; rw [hlt_c (mem_polyDegLTFinsetFq.mp hF1) (by omega), zero_pow (by norm_num)]; rw [hlt_c (mem_polyDegLTFinsetFq.mp hF2) (by omega), zero_pow (by norm_num)]]
      · simp only [V0, V1, V2, h1, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte] at hF0 hF1 hF2; split_ifs <;> [rw [hlt_c (mem_polyDegLTFinsetFq.mp hF0) (by omega), zero_pow (by norm_num)]; rw [hle_c (mem_monicsFinsetFq.mp hF1).2 (by omega), zero_pow (by norm_num)]; rw [hlt_c (mem_polyDegLTFinsetFq.mp hF2) (by omega), zero_pow (by norm_num)]]
      · simp only [V0, V1, V2, h2', show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hF0 hF1 hF2; split_ifs <;> [rw [hlt_c (mem_polyDegLTFinsetFq.mp hF0) (by omega), zero_pow (by norm_num)]; rw [hlt_c (mem_polyDegLTFinsetFq.mp hF1) (by omega), zero_pow (by norm_num)]; rw [hle_c (mem_monicsFinsetFq.mp hF2).2 (by omega), zero_pow (by norm_num)]]
  have hinj : Set.InjOn (fun p : (Fq[X] × Fq[X]) × Fq[X] => f3CombineFq p.2 p.1.1 p.1.2) (↑((V1 ×ˢ V2) ×ˢ V0)) := fun p1 _ p2 _ heq => by
    have h0 : p1.2 = p2.2 := (by ext k; exact hcube_inj _ _ (by have := congrArg (fun f => f.coeff (3 * k)) heq; simpa [coeff_f3CombineFq] using this)); have h1 : p1.1.1 = p2.1.1 := (by ext k; exact hcube_inj _ _ (by have := congrArg (fun f => f.coeff (3 * k + 1)) heq; simpa [coeff_f3CombineFq, show (3 * k + 1) % 3 = 1 by omega, show (3 * k + 1) / 3 = k by omega] using this))
    have h2' : p1.1.2 = p2.1.2 := (by ext k; exact hcube_inj _ _ (by have := congrArg (fun f => f.coeff (3 * k + 2)) heq; simpa [coeff_f3CombineFq, show (3 * k + 2) % 3 = 2 by omega, show (3 * k + 2) / 3 = k by omega] using this)); exact Prod.ext (Prod.ext h1 h2') h0
  have himg : ((V1 ×ˢ V2) ×ˢ V0).image (fun p => f3CombineFq p.2 p.1.1 p.1.2) = monicsFinsetFq Fq n :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hmaps)
      (by rw [Finset.card_image_of_injOn hinj, Finset.card_product, hcard_prod])
  rw [← himg, Finset.sum_image hinj, Finset.sum_product]; refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun F0 _ => ?_; rw [deriv_f3CombineFq]; split_ifs with h0; · rfl
  congr 1; exact_mod_cast quadPolyChar_congr (FprimeFq_dvd_sub_A0Fq F0 p.1 p.2)
lemma fiber_gcd_layer_card_le {Fq : Type*} [Field Fq] [DecidableEq Fq] [Fintype Fq] {V1 V2 : Finset Fq[X]} {m g : ℕ} (hV1 : ∀ f ∈ V1, f.degree < ((m + 1 : ℕ) : WithBot ℕ)) (hV2 : ∀ f ∈ V2, f.degree < ((m + 1 : ℕ) : WithBot ℕ)) (hg : g ≤ m + 1) : ((V1 ×ˢ V2).filter fun p => (p.1 ≠ 0 ∨ p.2 ≠ 0) ∧ (normalize (EuclideanDomain.gcd p.1 p.2)).natDegree = g).card ≤ (Fintype.card Fq) ^ (2 * m + 2 - g) := by
  have hcov : ((V1 ×ˢ V2).filter fun p => (p.1 ≠ 0 ∨ p.2 ≠ 0) ∧ (normalize (EuclideanDomain.gcd p.1 p.2)).natDegree = g) ⊆ ((monicsFinsetFq Fq g ×ˢ polyDegLTFinsetFq Fq (m + 1 - g)) ×ˢ polyDegLTFinsetFq Fq (m + 1 - g)).image
        fun t => (t.1.1 * t.1.2, t.1.1 * t.2) := fun p hp => by
    rcases Finset.mem_filter.mp hp with ⟨hp12, hne, hgd⟩; rcases Finset.mem_product.mp hp12 with ⟨hp1, hp2⟩; let G := normalize (EuclideanDomain.gcd p.1 p.2); have hG0 : G ≠ 0 := fun hz => (by have h0 := EuclideanDomain.gcd_eq_zero_iff.mp (normalize_eq_zero.mp hz); rcases hne with h | h <;> exact h (by simp [h0]))
    have hGm : G.Monic := Polynomial.monic_normalize (fun hz => hG0 (by simp [G, hz])); rcases dvd_trans (normalize_associated _).dvd (EuclideanDomain.gcd_dvd_left p.1 p.2) with ⟨q1, hq1'⟩; rcases dvd_trans (normalize_associated _).dvd (EuclideanDomain.gcd_dvd_right p.1 p.2) with ⟨q2, hq2'⟩
    have hq1_lt : q1.degree < ((m + 1 - g : ℕ) : WithBot ℕ) := by
      by_cases hq10 : q1 = 0; · simp [hq10]
      have hd := hV1 p.1 hp1; rw [hq1', degree_eq_natDegree (mul_ne_zero hGm.ne_zero hq10), natDegree_mul hGm.ne_zero hq10, hgd] at hd; have hlt : g + q1.natDegree < m + 1 := WithBot.coe_lt_coe.mp hd; rw [degree_eq_natDegree hq10]; exact Nat.cast_lt.mpr (by omega)
    have hq2_lt : q2.degree < ((m + 1 - g : ℕ) : WithBot ℕ) := by
      by_cases hq20 : q2 = 0; · simp [hq20]
      have hd := hV2 p.2 hp2; rw [hq2', degree_eq_natDegree (mul_ne_zero hGm.ne_zero hq20), natDegree_mul hGm.ne_zero hq20, hgd] at hd; have hlt : g + q2.natDegree < m + 1 := WithBot.coe_lt_coe.mp hd; rw [degree_eq_natDegree hq20]; exact Nat.cast_lt.mpr (by omega)
    exact Finset.mem_image.mpr ⟨((G, q1), q2), Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨mem_monicsFinsetFq.mpr ⟨hGm, hgd⟩, mem_polyDegLTFinsetFq.mpr hq1_lt⟩, mem_polyDegLTFinsetFq.mpr hq2_lt⟩, Prod.ext hq1'.symm hq2'.symm⟩
  calc _ ≤ (((monicsFinsetFq Fq g ×ˢ polyDegLTFinsetFq Fq (m + 1 - g)) ×ˢ polyDegLTFinsetFq Fq (m + 1 - g)).image _).card := Finset.card_le_card hcov
    _ ≤ ((monicsFinsetFq Fq g ×ˢ polyDegLTFinsetFq Fq (m + 1 - g)) ×ˢ polyDegLTFinsetFq Fq (m + 1 - g)).card := Finset.card_image_le
    _ = (Fintype.card Fq) ^ (2 * m + 2 - g) := by rw [Finset.card_product, Finset.card_product, card_monicsFinsetFq, card_polyDegLTFinsetFq, ← pow_add, ← pow_add]; congr 1; omega
lemma badFib_card_le {Fq : Type*} [Field Fq] [DecidableEq Fq] [Fintype Fq] [CharP Fq 3] {n : ℕ} (hn : 600 ≤ n) : let q := Fintype.card Fq; let m := n / 3; let m0 := if n % 3 = 0 then m else m + 1
    let gCut := n / 144 + 1; let tCut := n / 288 + 1; let V1 := if n % 3 = 0 then polyDegLTFinsetFq Fq m else if n % 3 = 1 then monicsFinsetFq Fq m else polyDegLTFinsetFq Fq (m + 1); let V2 := if n % 3 = 2 then monicsFinsetFq Fq m else polyDegLTFinsetFq Fq m
    ((V1 ×ˢ V2).filter fun p => ¬ (FprimeFq p.1 p.2 ≠ 0 ∧ (normalize (EuclideanDomain.gcd p.1 p.2)).natDegree ≤ gCut ∧ n - 3 * tCut ≤ (FprimeFq p.1 p.2).natDegree)).card ≤ 2 * q ^ 2 * q ^ (n - m0 - gCut) := by
  intro q m m0 gCut tCut V1 V2; have hq3 : 3 ≤ q := (by obtain ⟨k, _, hk⟩ := FiniteField.card Fq 3; dsimp only [q]; rw [hk]; exact le_trans (by norm_num) (Nat.le_self_pow k.ne_zero 3)); have hq2 : 2 ≤ q := (by omega)
  have hV1_deg : ∀ f ∈ V1, f.degree < ((m + 1 : ℕ) : WithBot ℕ) := fun f hf => by
    dsimp only [V1] at hf; split_ifs at hf; · exact lt_trans (mem_polyDegLTFinsetFq.mp hf) (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m))
    · rcases mem_monicsFinsetFq.mp hf with ⟨hm1, hd1⟩; rw [degree_eq_natDegree hm1.ne_zero, hd1]; exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m)
    · exact mem_polyDegLTFinsetFq.mp hf
  have hV2_deg : ∀ f ∈ V2, f.degree < ((m + 1 : ℕ) : WithBot ℕ) := fun f hf => by
    dsimp only [V2] at hf; split_ifs at hf; · rcases mem_monicsFinsetFq.mp hf with ⟨hm2, hd2⟩; rw [degree_eq_natDegree hm2.ne_zero, hd2]; exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m)
    · exact lt_trans (mem_polyDegLTFinsetFq.mp hf) (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m))
  let B_gcd := (V1 ×ˢ V2).filter fun p => gCut < (normalize (EuclideanDomain.gcd p.1 p.2)).natDegree ∨ (p.1 = 0 ∧ p.2 = 0); let B_low := (V1 ×ˢ V2).filter fun p => FprimeFq p.1 p.2 = 0 ∨ (FprimeFq p.1 p.2).natDegree < n - 3 * tCut
  have hsub : ((V1 ×ˢ V2).filter fun p => ¬ (FprimeFq p.1 p.2 ≠ 0 ∧ (normalize (EuclideanDomain.gcd p.1 p.2)).natDegree ≤ gCut ∧ n - 3 * tCut ≤ (FprimeFq p.1 p.2).natDegree)) ⊆ B_gcd ∪ B_low := fun p hp => by
    rcases Finset.mem_filter.mp hp with ⟨hp12, hng⟩; rw [Finset.mem_union]; by_cases hfp : FprimeFq p.1 p.2 = 0 ∨ (FprimeFq p.1 p.2).natDegree < n - 3 * tCut; · exact Or.inr (Finset.mem_filter.mpr ⟨hp12, hfp⟩)
    · push Not at hfp; refine Or.inl (Finset.mem_filter.mpr ⟨hp12, Or.inl ?_⟩); by_contra hle; exact hng ⟨hfp.1, by omega, by omega⟩
  have hm0_b : m ≤ m0 ∧ m0 ≤ m + 1 ∧ n ≤ 3 * m0 := (by dsimp only [m0, m]; split_ifs <;> omega)
  have hB_gcd_le : B_gcd.card ≤ q ^ 2 * q ^ (n - m0 - gCut) := by
    have hcov : B_gcd ⊆ (Finset.Icc (gCut + 1) (m + 1)).biUnion (fun g =>
        (V1 ×ˢ V2).filter fun p => (p.1 ≠ 0 ∨ p.2 ≠ 0) ∧ (normalize (EuclideanDomain.gcd p.1 p.2)).natDegree = g) ∪ {(0, 0)} := fun p hp => by
      rcases Finset.mem_filter.mp hp with ⟨hp12, hcond⟩; rw [Finset.mem_union]; by_cases h00 : p.1 = 0 ∧ p.2 = 0; · exact Or.inr (Finset.mem_singleton.mpr (Prod.ext h00.1 h00.2))
      left; have hg_gt := hcond.resolve_right h00; have hne : p.1 ≠ 0 ∨ p.2 ≠ 0 := (by by_contra h; push Not at h; exact h00 h)
      have hg_le : (normalize (EuclideanDomain.gcd p.1 p.2)).natDegree ≤ m + 1 := by
        rcases hne with hp10 | hp20; · have hdvd := dvd_trans (normalize_associated _).dvd (EuclideanDomain.gcd_dvd_left p.1 p.2); have h1 := Polynomial.natDegree_le_of_dvd hdvd hp10; have h2 := hV1_deg p.1 (Finset.mem_product.mp hp12).1; rw [degree_eq_natDegree hp10] at h2; have : p.1.natDegree < m + 1 := WithBot.coe_lt_coe.mp h2; omega
        · have hdvd := dvd_trans (normalize_associated _).dvd (EuclideanDomain.gcd_dvd_right p.1 p.2); have h1 := Polynomial.natDegree_le_of_dvd hdvd hp20; have h2 := hV2_deg p.2 (Finset.mem_product.mp hp12).2; rw [degree_eq_natDegree hp20] at h2; have : p.2.natDegree < m + 1 := WithBot.coe_lt_coe.mp h2; omega
      exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_Icc.mpr ⟨by omega, hg_le⟩, Finset.mem_filter.mpr ⟨hp12, hne, rfl⟩⟩
    have hsum_le : ∑ g ∈ Finset.Icc (gCut + 1) (m + 1), q ^ (2 * m + 2 - g) ≤ 2 * q ^ (2 * m + 2 - (gCut + 1)) := by
      have haux : ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1), q ^ (m + 1 + i) ≤ 2 * q ^ (m + 1 + k) := fun k => (by induction k with | zero => simp; omega | succ k ih => rw [Finset.sum_range_succ]; have h2q : 2 * q ^ (m + 1 + k) ≤ q ^ (m + 1 + (k + 1)) := (by rw [show m + 1 + (k + 1) = (m + 1 + k) + 1 by omega, pow_succ, mul_comm 2]; exact Nat.mul_le_mul_left _ hq2); omega)
      have hbij : ∑ g ∈ Finset.Icc (gCut + 1) (m + 1), q ^ (2 * m + 2 - g) = ∑ i ∈ Finset.range (m + 1 - (gCut + 1) + 1), q ^ (m + 1 + i) :=
        Finset.sum_bij (fun g _ => m + 1 - g) (fun g hg => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hg; omega))
          (fun g1 hg1 g2 hg2 h => by have := Finset.mem_Icc.mp hg1; have := Finset.mem_Icc.mp hg2; omega)
          (fun i hi => ⟨m + 1 - i, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hi; omega), by have := Finset.mem_range.mp hi; omega⟩)
          (fun g hg => by have := Finset.mem_Icc.mp hg; congr 1; omega)
      rw [hbij]; have := haux (m + 1 - (gCut + 1)); rwa [show m + 1 + (m + 1 - (gCut + 1)) = 2 * m + 2 - (gCut + 1) by omega] at this
    have hbi := le_trans (Finset.card_le_card hcov) (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun g hg => fiber_gcd_layer_card_le hV1_deg hV2_deg (Finset.mem_Icc.mp hg).2)) _)); simp only [Finset.card_singleton] at hbi; have hexp : 2 * m + 2 - (gCut + 1) ≤ 1 + (n - m0 - gCut) := (by dsimp only [m0, m, gCut]; split_ifs <;> omega)
    have h1 : q ^ (2 * m + 2 - (gCut + 1)) ≤ q ^ (1 + (n - m0 - gCut)) := Nat.pow_le_pow_right (by omega) hexp; have h2' : q ^ 2 * q ^ (n - m0 - gCut) = q * q ^ (1 + (n - m0 - gCut)) := (by rw [← pow_add, ← pow_succ']; congr 1; omega); have hpos : 1 ≤ q ^ (1 + (n - m0 - gCut)) := Nat.pow_pos (by omega); nlinarith
  have hB_low_le : B_low.card ≤ q ^ 2 * q ^ (n - m0 - gCut) := by
    have hsub_low : B_low ⊆ polyDegLTFinsetFq Fq (m + 1 - tCut) ×ˢ polyDegLTFinsetFq Fq (m + 1 - tCut) := fun ⟨F1, F2⟩ hp => by
      rcases Finset.mem_filter.mp hp with ⟨_, hcond⟩
      have hfp_deg : ∀ k : ℕ, m + 1 - tCut ≤ k → F1.coeff k = 0 ∧ F2.coeff k = 0 := fun k hk => by
        have h1 : (FprimeFq F1 F2).coeff (3 * k) = (F1.coeff k) ^ 3 := by
          unfold FprimeFq; rw [coeff_sub, coeff_cube_char3]; have hX0 : (X * F2 ^ 3).coeff (3 * k) = 0 := (by cases k with | zero => simp | succ k => rw [show 3 * (k + 1) = (3 * k + 2) + 1 by omega, coeff_X_mul, coeff_cube_char3]; simp [show ¬ 3 ∣ (3 * k + 2) by omega])
          rw [hX0]; simp [Nat.mul_div_cancel_left k (by norm_num : 0 < 3)]
        have h2' : (FprimeFq F1 F2).coeff (3 * k + 1) = -((F2.coeff k) ^ 3) := (by unfold FprimeFq; rw [coeff_sub, coeff_cube_char3, coeff_X_mul, coeff_cube_char3]; simp [show ¬ 3 ∣ (3 * k + 1) by omega, Nat.mul_div_cancel_left k (by norm_num : 0 < 3)])
        have hz1 : (FprimeFq F1 F2).coeff (3 * k) = 0 := by
          rcases hcond with h0 | hlt; · rw [h0, coeff_zero]
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by dsimp only [m, tCut] at hk hlt ⊢; omega)
        have hz2 : (FprimeFq F1 F2).coeff (3 * k + 1) = 0 := by
          rcases hcond with h0 | hlt; · rw [h0, coeff_zero]
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by dsimp only [m, tCut] at hk hlt ⊢; omega)
        exact ⟨eq_zero_of_pow_eq_zero (by rw [← h1, hz1]), eq_zero_of_pow_eq_zero (neg_eq_zero.mp (by rw [← h2', hz2]))⟩
      exact Finset.mem_product.mpr ⟨mem_polyDegLTFinsetFq.mpr (by rw [Polynomial.degree_lt_iff_coeff_zero]; exact fun k hk => (hfp_deg k hk).1), mem_polyDegLTFinsetFq.mpr (by rw [Polynomial.degree_lt_iff_coeff_zero]; exact fun k hk => (hfp_deg k hk).2)⟩
    calc B_low.card ≤ (polyDegLTFinsetFq Fq (m + 1 - tCut) ×ˢ polyDegLTFinsetFq Fq (m + 1 - tCut)).card := Finset.card_le_card hsub_low
      _ = q ^ (2 * (m + 1 - tCut)) := by rw [Finset.card_product, card_polyDegLTFinsetFq, ← pow_add]; congr 1; omega
      _ ≤ q ^ (2 + (n - m0 - gCut)) := Nat.pow_le_pow_right (by omega) (by dsimp only [m0, m, tCut, gCut]; split_ifs <;> omega)
      _ = q ^ 2 * q ^ (n - m0 - gCut) := pow_add q 2 _
  calc _ ≤ (B_gcd ∪ B_low).card := Finset.card_le_card hsub
    _ ≤ B_gcd.card + B_low.card := Finset.card_union_le _ _
    _ ≤ 2 * q ^ 2 * q ^ (n - m0 - gCut) := by linarith
lemma goodFib_single_bound {Fq : Type*} [Field Fq] [DecidableEq Fq] [Fintype Fq] [CharP Fq 3] (h2 : (2 : Fq) ≠ 0) {σ : Fq[X] × Fq[X] → ℤ} (hσ : ∀ p, |σ p| ≤ 1) {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn600 : 600 ≤ n) (hN_abs : ∀ D ω : ℕ, D ≤ n → (∀ k : ℕ, 1 ≤ k → ω ≤ (Fintype.card Fq) ^ k + D / k) → 16 * (n : ℝ) * (Fintype.card Fq : ℝ) ^ 8 * (2 * ((AllMod3Lagrange.doubleFactorialOdd 6 : ℝ) + 24)) ^ ω ≤ (Fintype.card Fq : ℝ) ^ ((ε / 2) * (n : ℝ))) {F1 F2 : Fq[X]} (hFp_le_n : (FprimeFq F1 F2).natDegree ≤ n) (hFp0 : FprimeFq F1 F2 ≠ 0)
    (hG_le : (normalize (EuclideanDomain.gcd F1 F2)).natDegree ≤ n / 144 + 1)
    (hFp_ge : n - 3 * (n / 288 + 1) ≤ (FprimeFq F1 F2).natDegree) :
    let q := Fintype.card Fq; let m := n / 3; let m0 := if n % 3 = 0 then m else m + 1; let V0 := if n % 3 = 0 then monicsFinsetFq Fq m else polyDegLTFinsetFq Fq (m + 1)
    |∑ F0 ∈ V0, (σ (0, FprimeFq F1 F2) : ℝ) * (quadPolyChar (A0Fq F0 F2) (FprimeFq F1 F2) : ℝ)| ≤ (q : ℝ) ^ (m0 : ℝ) * (q : ℝ) ^ ((-(1 : ℝ) / 144 + ε / 2) * (n : ℝ)) * (q : ℝ) ^ (normalize (EuclideanDomain.gcd F1 F2)).natDegree := by
  intro q m m0 V0; have hm0_b : m ≤ m0 ∧ m0 ≤ m + 1 ∧ n ≤ 3 * m0 := (by dsimp only [m0, m]; split_ifs <;> omega)
  have hq3 : 3 ≤ q := (by obtain ⟨k, _, hk⟩ := FiniteField.card Fq 3; dsimp only [q]; rw [hk]; exact le_trans (by norm_num) (Nat.le_self_pow k.ne_zero 3))
  have hq2 : 2 ≤ q := (by omega); have hqp : (0 : ℝ) < (q : ℝ) := (by exact_mod_cast (by omega : 0 < q)); have hq1 : (1 : ℝ) ≤ (q : ℝ) := (by exact_mod_cast (by omega : 1 ≤ q)); let C6 : ℝ := (AllMod3Lagrange.doubleFactorialOdd 6 : ℝ) + 24; have hC6 : 1 ≤ C6 := (by dsimp only [C6]; norm_num [AllMod3Lagrange.doubleFactorialOdd]); set G := normalize (EuclideanDomain.gcd F1 F2); let g := G.natDegree; have hg_le : g ≤ n / 144 + 1 := hG_le; obtain ⟨M_sf, S_even, Γ0, hMm, hMsf, hMd_le, hMd_ge, hSev_G, hU_props, hdecomp⟩ := f0_fiber_general_decomp h2 hFp0; let D := M_sf.natDegree
  have hMd_ge' : (FprimeFq F1 F2).natDegree ≤ D + 4 * g := hMd_ge; have hD_le_n : D ≤ n := le_trans hMd_le hFp_le_n; have hD_ge : n - 3 * (n / 288 + 1) - 4 * (n / 144 + 1) ≤ D := (by omega); have hD_pos : 1 ≤ D := (by omega)
  have hSev_card_le : S_even.card ≤ g := by
    have hU := (hU_props S_even (Finset.Subset.refl S_even)).2.2; have hdeg_sum : (∏ P ∈ S_even, P).natDegree = ∑ P ∈ S_even, P.natDegree := Polynomial.natDegree_prod S_even (fun P => P) fun P hP => (hSev_G P hP).2.1.ne_zero
    have hge1 : S_even.card ≤ ∑ P ∈ S_even, P.natDegree :=
      calc S_even.card = ∑ _P ∈ S_even, 1 := by simp
        _ ≤ ∑ P ∈ S_even, P.natDegree := Finset.sum_le_sum fun P hP => by have hPi := (hSev_G P hP).2.1; by_contra h0; push Not at h0; have hd0 : P.natDegree = 0 := (by omega); exact hPi.not_isUnit (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]; exact Polynomial.isUnit_C.mpr (Ne.isUnit fun hc => hPi.ne_zero (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, hc, map_zero])))
    have hUg : (∏ P ∈ S_even, P).natDegree ≤ g := hU; omega
  have hU_bound : ∀ U ∈ S_even.powerset,
      |∑ F0 ∈ V0, if (∏ P ∈ U, P) ∣ F0 then (quadPolyChar (F0 - G * Γ0) M_sf : ℝ) else 0| ≤ (q : ℝ) ^ (m0 : ℝ) * (q : ℝ) ^ ((-(1 : ℝ) / 144 + ε / 2) * (n : ℝ)) * (q : ℝ) ^ (g - S_even.card) := fun U hU => by
    set dU := ∏ P ∈ U, P; obtain ⟨hdUm, hdUG, hdU_deg_le⟩ := hU_props U (Finset.mem_powerset.mp hU); let du := dU.natDegree; rcases hdUG with ⟨qG, hqG⟩; have hqG' : G = dU * qG := hqG; let m0' := m0 - du; let Γ' := -(qG * Γ0) - if n % 3 = 0 then 0 else X ^ m0'; have hdu_le_g : du ≤ g := hdU_deg_le; have hdu_le_m : du ≤ m := (by dsimp only [m]; omega)
    have hdiv_sum : |∑ F0 ∈ V0, if dU ∣ F0 then (quadPolyChar (F0 - G * Γ0) M_sf : ℝ) else 0| ≤
        |∑ w ∈ monicsFinsetFq Fq m0', (quadPolyChar (w + Γ') M_sf : ℝ)| := by
      have hsub_eq : (∑ F0 ∈ V0, if dU ∣ F0 then quadPolyChar (F0 - G * Γ0) M_sf else 0) = quadPolyChar dU M_sf * (∑ w ∈ (if n % 3 = 0 then monicsFinsetFq Fq m0' else polyDegLTFinsetFq Fq m0'), quadPolyChar (w - qG * Γ0) M_sf) := by
        rw [← Finset.sum_filter, Finset.mul_sum]; refine Finset.sum_bij (fun F0 _ => F0 / dU) ?_ ?_ ?_ ?_
        · intro F0 hF0; rcases Finset.mem_filter.mp hF0 with ⟨hF0V, ⟨w, hw⟩⟩; rw [hw, mul_div_cancel_left₀ w hdUm.ne_zero]; dsimp only [V0, m0', m0] at hF0V ⊢; split_ifs at hF0V ⊢ with h0
          · rcases mem_monicsFinsetFq.mp hF0V with ⟨hFm, hFd⟩; have hw0 : w ≠ 0 := fun hz => hFm.ne_zero (by rw [hw, hz, mul_zero]); have hwm : w.Monic := (by have := congrArg leadingCoeff hw; rw [hFm.leadingCoeff, leadingCoeff_mul, hdUm.leadingCoeff, one_mul] at this; exact this.symm); exact mem_monicsFinsetFq.mpr ⟨hwm, by rw [hw, natDegree_mul hdUm.ne_zero hw0] at hFd; change du + w.natDegree = m at hFd; omega⟩
          · by_cases hw0 : w = 0; · exact mem_polyDegLTFinsetFq.mpr (by simp [hw0])
            have hlt := mem_polyDegLTFinsetFq.mp hF0V; rw [hw, degree_eq_natDegree (mul_ne_zero hdUm.ne_zero hw0), natDegree_mul hdUm.ne_zero hw0] at hlt; have hlt' : dU.natDegree + w.natDegree < m + 1 := WithBot.coe_lt_coe.mp hlt; exact mem_polyDegLTFinsetFq.mpr (by rw [degree_eq_natDegree hw0]; exact Nat.cast_lt.mpr (by change du + w.natDegree < m + 1 at hlt'; omega))
        · intro F1 hF1 F2 hF2 heq; rcases (Finset.mem_filter.mp hF1).2 with ⟨w1, hw1⟩; rcases (Finset.mem_filter.mp hF2).2 with ⟨w2, hw2⟩; rw [hw1, hw2, mul_div_cancel_left₀ _ hdUm.ne_zero, mul_div_cancel_left₀ _ hdUm.ne_zero] at heq; rw [hw1, hw2, heq]
        · intro w hw; refine ⟨dU * w, Finset.mem_filter.mpr ⟨?_, dvd_mul_right dU w⟩, mul_div_cancel_left₀ w hdUm.ne_zero⟩; dsimp only [V0, m0', m0] at hw ⊢; split_ifs at hw ⊢ with h0
          · rcases mem_monicsFinsetFq.mp hw with ⟨hwm, hwd⟩; exact mem_monicsFinsetFq.mpr ⟨hdUm.mul hwm, by rw [natDegree_mul hdUm.ne_zero hwm.ne_zero, hwd]; change du + (m - du) = m; omega⟩
          · by_cases hw0 : w = 0; · exact mem_polyDegLTFinsetFq.mpr (by simp [hw0])
            have hlt := mem_polyDegLTFinsetFq.mp hw; rw [degree_eq_natDegree hw0] at hlt; have hlt' : w.natDegree < m + 1 - du := WithBot.coe_lt_coe.mp hlt; exact mem_polyDegLTFinsetFq.mpr (by rw [degree_eq_natDegree (mul_ne_zero hdUm.ne_zero hw0), natDegree_mul hdUm.ne_zero hw0]; exact Nat.cast_lt.mpr (by change du + w.natDegree < m + 1; omega))
        · intro F0 hF0; rcases (Finset.mem_filter.mp hF0).2 with ⟨w, hw⟩; rw [hw, mul_div_cancel_left₀ w hdUm.ne_zero, hqG', show dU * w - dU * qG * Γ0 = dU * (w - qG * Γ0) by ring, quadPolyChar_mul_left h2]
      have hshift : (∑ w ∈ (if n % 3 = 0 then monicsFinsetFq Fq m0' else polyDegLTFinsetFq Fq m0'), quadPolyChar (w - qG * Γ0) M_sf) = ∑ w ∈ monicsFinsetFq Fq m0', quadPolyChar (w + Γ') M_sf := by
        dsimp only [Γ']; split_ifs with h0
        · exact Finset.sum_congr rfl fun w _ => by congr 1; ring
        · have hball : polyDegLTFinsetFq Fq m0' = polyBallFq 0 m0' := (by ext p; rw [mem_polyDegLTFinsetFq, mem_polyBallFq, sub_zero]); rw [hball]; simpa only [sub_eq_add_neg, add_zero] using sum_polyBallFq_eq_monics (0 : Fq[X]) (-(qG * Γ0)) M_sf m0'
      have hcast : (∑ F0 ∈ V0, if dU ∣ F0 then (quadPolyChar (F0 - G * Γ0) M_sf : ℝ) else 0) = (quadPolyChar dU M_sf : ℝ) * (∑ w ∈ monicsFinsetFq Fq m0', (quadPolyChar (w + Γ') M_sf : ℝ)) := by
        have htot := hsub_eq.trans (congrArg (quadPolyChar dU M_sf * ·) hshift)
        simpa only [Int.cast_sum, Int.cast_mul, apply_ite (Int.cast (R := ℝ)), Int.cast_zero] using congrArg (fun z : ℤ => (z : ℝ)) htot
      rw [hcast, abs_mul]; have h1 : |(quadPolyChar dU M_sf : ℝ)| ≤ 1 := (by exact_mod_cast quadPolyChar_abs_le_one dU M_sf)
      nlinarith [abs_nonneg (∑ w ∈ monicsFinsetFq Fq m0', (quadPolyChar (w + Γ') M_sf : ℝ))]
    have hm0'_lo : D / 12 + 1 ≤ m0' := (by dsimp only [m0', m] at hm0_b ⊢; omega); have hm0'_hi : 2 * m0' - D / 12 ≤ D := (by dsimp only [m0', m] at hm0_b ⊢; omega)
    have hlarge : q ^ ((m0' - D / 12) / 2 + 1) + D ≤ q ^ (m0' - D / 12) / 2 := by
      let dA := m0' - D / 12; have hdA_ge : 140 ≤ dA := (by dsimp only [dA, m0', m] at hm0_b ⊢; omega); have h1 : q ^ (dA / 2 + 1) * q ^ 4 ≤ q ^ dA := (by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega))
      have hpow3 : ∀ t : ℕ, 6 ≤ t → 10 * t ≤ 3 ^ t := fun t ht => by
        induction t with
        | zero => omega
        | succ t ih =>
          by_cases ht6 : t < 6; · have : t = 5 := (by omega); subst this; norm_num
          · have := ih (by omega); rw [pow_succ]; omega
      have hD_le_5 : D ≤ 5 * dA := (by dsimp only [dA, m0', m] at hm0_b ⊢; omega); have hD_lt : D ≤ q ^ (dA / 2 + 1) := le_trans (by have := hpow3 (dA / 2 + 1) (by omega); omega) (Nat.pow_le_pow_left hq3 _); have hq4 : 81 ≤ q ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hq3 4); have hmul81 : 81 * q ^ (dA / 2 + 1) ≤ q ^ dA := le_trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ hq4) h1; change q ^ (dA / 2 + 1) + D ≤ q ^ dA / 2; omega
    have hburg := burgess_unconditional_Fq (Fq := Fq) (Γ := Γ') h2 hMm hMsf rfl (r := 6) (by norm_num) hD_pos hm0'_lo hm0'_hi hlarge
    have hpref : 8 * (m0' : ℝ) * (q : ℝ) ^ 7 * C6 ^ (normalizedFactors M_sf).toFinset.card ≤ (q : ℝ) ^ ((ε / 2) * (n : ℝ)) := by
      have h1 := hN_abs D (normalizedFactors M_sf).toFinset.card hD_le_n (fun k hk => card_omega_le hMm hMsf hk); have hm0'_le : (m0' : ℝ) ≤ (n : ℝ) := (by exact_mod_cast (by dsimp only [m0', m] at hm0_b ⊢; omega : m0' ≤ n)); have hq78 : (q : ℝ) ^ 7 ≤ (q : ℝ) ^ 8 := pow_le_pow_right₀ hq1 (by norm_num); exact le_trans (mul_le_mul (by nlinarith [pow_nonneg (le_of_lt hqp) 7]) (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by positivity)) h1
    have h12 : |∑ w ∈ monicsFinsetFq Fq m0', (quadPolyChar (w + Γ') M_sf : ℝ)| ^ 12 ≤ ((q : ℝ) ^ (m0 : ℝ) * (q : ℝ) ^ ((-(1 : ℝ) / 144 + ε / 2) * (n : ℝ)) * (q : ℝ) ^ (g - S_even.card)) ^ 12 := by
      have hstep : (8 * (m0' : ℝ) * (q : ℝ) ^ 7 * C6 ^ (normalizedFactors M_sf).toFinset.card) * ((q : ℝ) ^ m0') ^ 12 * (q : ℝ) ^ (-(12 * ((((m0' : ℝ) / (D : ℝ) - (7 : ℝ) / 24) / 6) * (D : ℝ)))) ≤ (q : ℝ) ^ ((ε / 2) * (n : ℝ)) * ((q : ℝ) ^ m0') ^ 12 * (q : ℝ) ^ (-(12 * ((((m0' : ℝ) / (D : ℝ) - (7 : ℝ) / 24) / 6) * (D : ℝ)))) := (by gcongr)
      have hburg' : |∑ w ∈ monicsFinsetFq Fq m0', (quadPolyChar (w + Γ') M_sf : ℝ)| ^ 12 ≤ (q : ℝ) ^ ((ε / 2) * (n : ℝ)) * ((q : ℝ) ^ m0') ^ 12 * (q : ℝ) ^ (-(12 * ((((m0' : ℝ) / (D : ℝ) - (7 : ℝ) / 24) / 6) * (D : ℝ)))) := by
        have h1 : (2 : ℕ) * 6 = 12 := rfl; have h2' : (6 : ℕ) + 1 = 7 := rfl; have h3' : ((6 : ℕ) : ℝ) = 6 := (by norm_num); have h4' : (4 : ℝ) * (6 : ℝ) = 24 := (by norm_num); have h5' : -(2 * (6 : ℝ) * (((m0' : ℝ) / (M_sf.natDegree : ℝ) - ((6 : ℝ) + 1) / (4 * (6 : ℝ))) / 6) * (M_sf.natDegree : ℝ)) = -(12 * ((((m0' : ℝ) / (D : ℝ) - (7 : ℝ) / 24) / 6) * (D : ℝ))) := (by dsimp only [D]; ring); dsimp only at hburg; rw [h1, h2', h3', h5', h4'] at hburg; exact le_trans hburg hstep
      refine le_trans hburg' ?_; rw [mul_pow, mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ m0'), ← Real.rpow_natCast (q : ℝ) m0', ← Real.rpow_mul (le_of_lt hqp), ← Real.rpow_add hqp, ← Real.rpow_add hqp, ← Real.rpow_natCast ((q : ℝ) ^ (m0 : ℝ)), ← Real.rpow_mul (le_of_lt hqp), ← Real.rpow_natCast ((q : ℝ) ^ ((-(1 : ℝ) / 144 + ε / 2) * (n : ℝ))), ← Real.rpow_mul (le_of_lt hqp), ← Real.rpow_natCast ((q : ℝ) ^ (g - S_even.card)), ← Real.rpow_natCast (q : ℝ) (g - S_even.card), ← Real.rpow_mul (le_of_lt hqp), ← Real.rpow_add hqp, ← Real.rpow_add hqp]
      apply Real.rpow_le_rpow_of_exponent_le hq1; have hDr : (D : ℝ) ≠ 0 := (by exact_mod_cast (by omega : D ≠ 0)); rw [show 12 * (((m0' : ℝ) / (D : ℝ) - 7 / 24) / 6 * (D : ℝ)) = 2 * (m0' : ℝ) - (7 : ℝ) / 12 * (D : ℝ) by field_simp [hDr]; ring]; have hm0'_r : (m0' : ℝ) = (m0 : ℝ) - (du : ℝ) := (by dsimp only [m0']; rw [Nat.cast_sub (by dsimp only [m] at hm0_b ⊢; omega)]); have h3m0 : (n : ℝ) ≤ 3 * (m0 : ℝ) := (by exact_mod_cast hm0_b.2.2); have hDn_r : (D : ℝ) ≤ (n : ℝ) := (by exact_mod_cast hD_le_n); have hgs : (0 : ℝ) ≤ ((g - S_even.card : ℕ) : ℝ) := Nat.cast_nonneg _
      have hdu0 : (0 : ℝ) ≤ (du : ℝ) := Nat.cast_nonneg _; have hεn : (0 : ℝ) ≤ (ε / 2) * (n : ℝ) := (by positivity); push_cast; linarith
    refine le_trans hdiv_sum (by by_contra hgt; push Not at hgt; have := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 12 ≠ 0); linarith)
  have hfib_rew : (∑ F0 ∈ V0, (σ (0, FprimeFq F1 F2) : ℝ) * (quadPolyChar (A0Fq F0 F2) (FprimeFq F1 F2) : ℝ)) = (σ (0, FprimeFq F1 F2) : ℝ) * ∑ U ∈ S_even.powerset, (-1 : ℝ) ^ U.card * (∑ F0 ∈ V0, if (∏ P ∈ U, P) ∣ F0 then (quadPolyChar (F0 - G * Γ0) M_sf : ℝ) else 0) := by
    rw [← Finset.mul_sum]; congr 1; have hsum_d : ∀ F0 : Fq[X], (quadPolyChar (A0Fq F0 F2) (FprimeFq F1 F2) : ℝ) = ∑ U ∈ S_even.powerset, (-1 : ℝ) ^ U.card * (if (∏ P ∈ U, P) ∣ F0 then (quadPolyChar (F0 - G * Γ0) M_sf : ℝ) else 0) := fun F0 => (by simpa only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, apply_ite (Int.cast (R := ℝ)), Int.cast_zero] using congrArg (fun z : ℤ => (z : ℝ)) (hdecomp F0)); simp_rw [hsum_d]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun U _ => (by rw [← Finset.mul_sum])
  rw [hfib_rew, abs_mul]; have hσ1 : |(σ (0, FprimeFq F1 F2) : ℝ)| ≤ 1 := (by exact_mod_cast hσ _)
  have hsum_U : |∑ U ∈ S_even.powerset, (-1 : ℝ) ^ U.card * (∑ F0 ∈ V0, if (∏ P ∈ U, P) ∣ F0 then (quadPolyChar (F0 - G * Γ0) M_sf : ℝ) else 0)| ≤ (q : ℝ) ^ (m0 : ℝ) * (q : ℝ) ^ ((-(1 : ℝ) / 144 + ε / 2) * (n : ℝ)) * (q : ℝ) ^ g :=
    calc |∑ U ∈ S_even.powerset, _| ≤ ∑ U ∈ S_even.powerset, |(-1 : ℝ) ^ U.card * (∑ F0 ∈ V0, if (∏ P ∈ U, P) ∣ F0 then (quadPolyChar (F0 - G * Γ0) M_sf : ℝ) else 0)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ U ∈ S_even.powerset, |∑ F0 ∈ V0, if (∏ P ∈ U, P) ∣ F0 then (quadPolyChar (F0 - G * Γ0) M_sf : ℝ) else 0| := Finset.sum_congr rfl fun U _ => by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      _ ≤ ∑ _U ∈ S_even.powerset, ((q : ℝ) ^ (m0 : ℝ) * (q : ℝ) ^ ((-(1 : ℝ) / 144 + ε / 2) * (n : ℝ)) * (q : ℝ) ^ (g - S_even.card)) := Finset.sum_le_sum hU_bound
      _ = (2 : ℝ) ^ S_even.card * ((q : ℝ) ^ (m0 : ℝ) * (q : ℝ) ^ ((-(1 : ℝ) / 144 + ε / 2) * (n : ℝ)) * (q : ℝ) ^ (g - S_even.card)) := by simp [Finset.card_powerset]
      _ ≤ (q : ℝ) ^ S_even.card * ((q : ℝ) ^ (m0 : ℝ) * (q : ℝ) ^ ((-(1 : ℝ) / 144 + ε / 2) * (n : ℝ)) * (q : ℝ) ^ (g - S_even.card)) := by gcongr; exact_mod_cast hq2
      _ = (q : ℝ) ^ (m0 : ℝ) * (q : ℝ) ^ ((-(1 : ℝ) / 144 + ε / 2) * (n : ℝ)) * (q : ℝ) ^ g := by have : (q : ℝ) ^ S_even.card * (q : ℝ) ^ (g - S_even.card) = (q : ℝ) ^ g := (by rw [← pow_add, Nat.add_sub_of_le hSev_card_le]); rw [show (q : ℝ) ^ S_even.card * ((q : ℝ) ^ (m0 : ℝ) * (q : ℝ) ^ ((-(1 : ℝ) / 144 + ε / 2) * (n : ℝ)) * (q : ℝ) ^ (g - S_even.card)) = (q : ℝ) ^ (m0 : ℝ) * (q : ℝ) ^ ((-(1 : ℝ) / 144 + ε / 2) * (n : ℝ)) * ((q : ℝ) ^ S_even.card * (q : ℝ) ^ (g - S_even.card)) by ring, this]
  nlinarith [abs_nonneg (∑ U ∈ S_even.powerset, (-1 : ℝ) ^ U.card * (∑ F0 ∈ V0, if (∏ P ∈ U, P) ∣ F0 then (quadPolyChar (F0 - G * Γ0) M_sf : ℝ) else 0))]
/-- **Unified Char-3 Full-Space Cancellation Engine (`F_3[T]` & `F_9[T]`, ALL `n mod 3`)**: For ANY finite field `Fq` of characteristic 3, any fiber-constant sign `σ` with `|σ| ≤ 1`, and any `ε > 0`, the full-space sum over ALL `F ∈ M_n(Fq[T])` is bounded by `q^((1 - 1/144 + ε) * n)` unconditionally. -/
theorem full_space_char3_cancellation_Fq {Fq : Type*} [Field Fq] [DecidableEq Fq] [Fintype Fq] [CharP Fq 3] (σ : Fq[X] × Fq[X] → ℤ) (hσ : ∀ p, |σ p| ≤ 1) (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → |(∑ F ∈ monicsFinsetFq Fq n, if derivative F = 0 then (0 : ℝ) else (σ (0, derivative F) : ℝ) * (quadPolyChar F (derivative F) : ℝ))| ≤ (Fintype.card Fq : ℝ) ^ ((1 - (1 : ℝ) / 144 + ε) * (n : ℝ)) := by
  have h2 : (2 : Fq) ≠ 0 := fun h => one_ne_zero (by have h3 : (3 : Fq) = 0 := CharP.cast_eq_zero Fq 3; linear_combination h3 - h : (1 : Fq) = 0); let q : ℕ := Fintype.card Fq; have hq3 : 3 ≤ q := (by obtain ⟨k, _, hk⟩ := FiniteField.card Fq 3; dsimp only [q]; rw [hk]; exact le_trans (by norm_num) (Nat.le_self_pow k.ne_zero 3)); have hq2 : 2 ≤ q := (by omega); have hqp : (0 : ℝ) < (q : ℝ) := (by exact_mod_cast (by omega : 0 < q)); have hq1 : (1 : ℝ) ≤ (q : ℝ) := (by exact_mod_cast (by omega : 1 ≤ q)); let C6 : ℝ := (AllMod3Lagrange.doubleFactorialOdd 6 : ℝ) + 24
  have hC6 : 1 ≤ C6 := (by dsimp only [C6]; norm_num [AllMod3Lagrange.doubleFactorialOdd]); obtain ⟨N_abs, hN_abs⟩ := prefactor_rpow_le_eps hq2 (2 * C6) (by linarith) (ε / 2) (by linarith); obtain ⟨N1, hN1⟩ := prefactor_rpow_le_eps hq2 1 le_rfl (ε / 2) (by linarith); refine ⟨max (max 600 N_abs) (max 1 N1), fun n hn => ?_⟩; have hn600 : 600 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn); have hnAbs : N_abs ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn); have hnN1 : N1 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  rw [f3CombineFq_monics_bij σ n]; let m := n / 3; let m0 := if n % 3 = 0 then m else m + 1; let gCut := n / 144 + 1; let tCut := n / 288 + 1; let V0 := if n % 3 = 0 then monicsFinsetFq Fq m else polyDegLTFinsetFq Fq (m + 1); let V1 := if n % 3 = 0 then polyDegLTFinsetFq Fq m else if n % 3 = 1 then monicsFinsetFq Fq m else polyDegLTFinsetFq Fq (m + 1); let V2 := if n % 3 = 2 then monicsFinsetFq Fq m else polyDegLTFinsetFq Fq m
  let isGood : Fq[X] × Fq[X] → Prop := fun p => FprimeFq p.1 p.2 ≠ 0 ∧ (normalize (EuclideanDomain.gcd p.1 p.2)).natDegree ≤ gCut ∧ n - 3 * tCut ≤ (FprimeFq p.1 p.2).natDegree; let goodFib := (V1 ×ˢ V2).filter isGood; let badFib := (V1 ×ˢ V2).filter fun p => ¬ isGood p; rw [← Finset.sum_filter_add_sum_filter_not (V1 ×ˢ V2) isGood]; have hm0_b : m ≤ m0 ∧ m0 ≤ m + 1 ∧ n ≤ 3 * m0 := (by dsimp only [m0, m]; split_ifs <;> omega)
  have hV0_card : V0.card = q ^ m0 := (by dsimp only [V0, m0]; split_ifs <;> simp [card_monicsFinsetFq, card_polyDegLTFinsetFq, q])
  have hV1_deg : ∀ f ∈ V1, f.degree < ((m + 1 : ℕ) : WithBot ℕ) := fun f hf => by
    dsimp only [V1] at hf; split_ifs at hf; · exact lt_trans (mem_polyDegLTFinsetFq.mp hf) (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m))
    · rcases mem_monicsFinsetFq.mp hf with ⟨hm1, hd1⟩; rw [degree_eq_natDegree hm1.ne_zero, hd1]; exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m)
    · exact mem_polyDegLTFinsetFq.mp hf
  have hV2_deg : ∀ f ∈ V2, f.degree < ((m + 1 : ℕ) : WithBot ℕ) := fun f hf => by
    dsimp only [V2] at hf; split_ifs at hf; · rcases mem_monicsFinsetFq.mp hf with ⟨hm2, hd2⟩; rw [degree_eq_natDegree hm2.ne_zero, hd2]; exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m)
    · exact lt_trans (mem_polyDegLTFinsetFq.mp hf) (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m))
  have hbad_sum : |∑ p ∈ badFib, ∑ F0 ∈ V0, if FprimeFq p.1 p.2 = 0 then (0 : ℝ) else (σ (0, FprimeFq p.1 p.2) : ℝ) * (quadPolyChar (A0Fq F0 p.2) (FprimeFq p.1 p.2) : ℝ)| ≤ 2 * (q : ℝ) ^ 2 * (q : ℝ) ^ ((1 - (1 : ℝ) / 144 + ε / 2) * (n : ℝ)) := by
    have htriv : |∑ p ∈ badFib, ∑ F0 ∈ V0, _| ≤ (badFib.card : ℝ) * (V0.card : ℝ) :=
      calc |∑ p ∈ badFib, _| ≤ ∑ p ∈ badFib, ∑ F0 ∈ V0, |if FprimeFq p.1 p.2 = 0 then (0 : ℝ) else (σ (0, FprimeFq p.1 p.2) : ℝ) * (quadPolyChar (A0Fq F0 p.2) (FprimeFq p.1 p.2) : ℝ)| := le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _p ∈ badFib, ∑ _F0 ∈ V0, (1 : ℝ) := Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun F0 _ => by
            split_ifs; · norm_num
            rw [abs_mul]; have h1 : |(σ (0, FprimeFq p.1 p.2) : ℝ)| ≤ 1 := (by exact_mod_cast hσ _)
            have h2' : |(quadPolyChar (A0Fq F0 p.2) (FprimeFq p.1 p.2) : ℝ)| ≤ 1 := (by exact_mod_cast quadPolyChar_abs_le_one _ _)
            nlinarith [abs_nonneg (σ (0, FprimeFq p.1 p.2) : ℝ), abs_nonneg (quadPolyChar (A0Fq F0 p.2) (FprimeFq p.1 p.2) : ℝ)]
        _ = (badFib.card : ℝ) * (V0.card : ℝ) := by simp
    have hbc : (badFib.card : ℝ) ≤ 2 * (q : ℝ) ^ 2 * (q : ℝ) ^ (n - m0 - gCut) := (by exact_mod_cast badFib_card_le (Fq := Fq) hn600); refine le_trans htriv (le_trans (mul_le_mul_of_nonneg_right hbc (Nat.cast_nonneg _)) ?_); rw [hV0_card, Nat.cast_pow, mul_assoc, ← pow_add, show n - m0 - gCut + m0 = n - gCut by dsimp only [m, gCut] at hm0_b ⊢; omega, ← Real.rpow_natCast (q : ℝ) (n - gCut)]; refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 ?_) (by positivity); rw [Nat.cast_sub (by dsimp only [gCut]; omega)]
    have hg_ge : (n : ℝ) / 144 ≤ (gCut : ℝ) := (by dsimp only [gCut]; rw [Nat.cast_add, Nat.cast_one]; have : n < 144 * (n / 144 + 1) := (by have := Nat.div_add_mod n 144; have := Nat.mod_lt n (by norm_num : 0 < 144); omega); have : (n : ℝ) < 144 * ((n / 144 : ℕ) + 1 : ℝ) := (by exact_mod_cast this); linarith); nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hsum_qg : ∑ p ∈ goodFib, (q : ℝ) ^ (normalize (EuclideanDomain.gcd p.1 p.2)).natDegree ≤ ((gCut + 1 : ℕ) : ℝ) * (q : ℝ) ^ 2 * (q : ℝ) ^ (n - m0) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (gCut + 1)) (g := fun p : Fq[X] × Fq[X] => (normalize (EuclideanDomain.gcd p.1 p.2)).natDegree) (fun p hp => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2.2.1))]
    calc ∑ g ∈ Finset.range (gCut + 1), ∑ p ∈ goodFib.filter (fun p => (normalize (EuclideanDomain.gcd p.1 p.2)).natDegree = g), (q : ℝ) ^ (normalize (EuclideanDomain.gcd p.1 p.2)).natDegree
        = ∑ g ∈ Finset.range (gCut + 1), ((goodFib.filter (fun p => (normalize (EuclideanDomain.gcd p.1 p.2)).natDegree = g)).card : ℝ) * (q : ℝ) ^ g :=
          Finset.sum_congr rfl fun g _ => by rw [Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]]; simp
      _ ≤ ∑ g ∈ Finset.range (gCut + 1), (q : ℝ) ^ (2 + (n - m0) - g) * (q : ℝ) ^ g := Finset.sum_le_sum fun g hg => by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity); have hg_le : g ≤ m + 1 := (by have := Finset.mem_range.mp hg; dsimp only [gCut, m]; omega)
          have hsub_g : goodFib.filter (fun p => (normalize (EuclideanDomain.gcd p.1 p.2)).natDegree = g) ⊆ (V1 ×ˢ V2).filter (fun p => (p.1 ≠ 0 ∨ p.2 ≠ 0) ∧ (normalize (EuclideanDomain.gcd p.1 p.2)).natDegree = g) := fun p hp => (by rcases Finset.mem_filter.mp hp with ⟨hpG, hgd⟩; rcases Finset.mem_filter.mp hpG with ⟨hp12, hFp0, _, _⟩; refine Finset.mem_filter.mpr ⟨hp12, ?_, hgd⟩; by_contra h0; push Not at h0; exact hFp0 (by unfold FprimeFq; simp [h0.1, h0.2]))
          exact_mod_cast le_trans (Finset.card_le_card hsub_g) (le_trans (fiber_gcd_layer_card_le hV1_deg hV2_deg hg_le) (Nat.pow_le_pow_right (by omega) (by dsimp only [m0, m]; split_ifs <;> omega)))
      _ = ((gCut + 1 : ℕ) : ℝ) * (q : ℝ) ^ 2 * (q : ℝ) ^ (n - m0) := by
          rw [Finset.sum_congr rfl fun g hg => by
            have hg_le : g ≤ 2 + (n - m0) := (by have := Finset.mem_range.mp hg; dsimp only [gCut, m] at hm0_b ⊢; omega)
            rw [← pow_add, Nat.sub_add_cancel hg_le, pow_add]]; simp [mul_assoc]
  have hgood_sum : |∑ p ∈ goodFib, ∑ F0 ∈ V0, if FprimeFq p.1 p.2 = 0 then (0 : ℝ) else (σ (0, FprimeFq p.1 p.2) : ℝ) * (quadPolyChar (A0Fq F0 p.2) (FprimeFq p.1 p.2) : ℝ)| ≤ ((gCut + 1 : ℕ) : ℝ) * (q : ℝ) ^ 2 * (q : ℝ) ^ ((1 - (1 : ℝ) / 144 + ε / 2) * (n : ℝ)) := by
    have hfib_le : ∀ p ∈ goodFib,
        |∑ F0 ∈ V0, if FprimeFq p.1 p.2 = 0 then (0 : ℝ) else (σ (0, FprimeFq p.1 p.2) : ℝ) * (quadPolyChar (A0Fq F0 p.2) (FprimeFq p.1 p.2) : ℝ)| ≤ (q : ℝ) ^ (m0 : ℝ) * (q : ℝ) ^ ((-(1 : ℝ) / 144 + ε / 2) * (n : ℝ)) * (q : ℝ) ^ (normalize (EuclideanDomain.gcd p.1 p.2)).natDegree := fun p hp => by
      rcases Finset.mem_filter.mp hp with ⟨hp12, hFp0, hG_le, hFp_ge⟩; rcases Finset.mem_product.mp hp12 with ⟨hp1, hp2⟩; simp only [hFp0, ↓reduceIte]
      have hFp_le : (FprimeFq p.1 p.2).natDegree ≤ n := by
        have h1 : p.1.natDegree ≤ m := by
          by_cases h0 : p.1 = 0; · simp [h0]
          have hd := hV1_deg p.1 hp1; rw [degree_eq_natDegree h0] at hd; have := Nat.cast_lt.mp hd; omega
        have h2' : 3 * p.2.natDegree + 1 ≤ n := by
          dsimp only [V2] at hp2; split_ifs at hp2 with h2m; · have := (mem_monicsFinsetFq.mp hp2).2; dsimp only [m] at this ⊢; omega
          · by_cases h0 : p.2 = 0; · simp [h0]; omega
            have hd := mem_polyDegLTFinsetFq.mp hp2; rw [degree_eq_natDegree h0] at hd; have : p.2.natDegree < m := WithBot.coe_lt_coe.mp hd; dsimp only [m] at this ⊢; omega
        unfold FprimeFq; refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_); · exact le_trans Polynomial.natDegree_pow_le (by dsimp only [m] at h1 ⊢; omega)
        · exact le_trans Polynomial.natDegree_mul_le (by rw [natDegree_X]; exact le_trans (Nat.add_le_add_left Polynomial.natDegree_pow_le 1) (by omega))
      exact goodFib_single_bound h2 hσ hε hn600 (hN_abs n hnAbs) hFp_le hFp0 hG_le hFp_ge
    calc |∑ p ∈ goodFib, _| ≤ ∑ p ∈ goodFib, _ := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ goodFib, ((q : ℝ) ^ (m0 : ℝ) * (q : ℝ) ^ ((-(1 : ℝ) / 144 + ε / 2) * (n : ℝ)) * (q : ℝ) ^ (normalize (EuclideanDomain.gcd p.1 p.2)).natDegree) := Finset.sum_le_sum hfib_le
      _ = ((q : ℝ) ^ (m0 : ℝ) * (q : ℝ) ^ ((-(1 : ℝ) / 144 + ε / 2) * (n : ℝ))) * ∑ p ∈ goodFib, (q : ℝ) ^ (normalize (EuclideanDomain.gcd p.1 p.2)).natDegree := by rw [Finset.mul_sum]
      _ ≤ ((q : ℝ) ^ (m0 : ℝ) * (q : ℝ) ^ ((-(1 : ℝ) / 144 + ε / 2) * (n : ℝ))) * (((gCut + 1 : ℕ) : ℝ) * (q : ℝ) ^ 2 * (q : ℝ) ^ (n - m0)) := mul_le_mul_of_nonneg_left hsum_qg (by positivity)
      _ = ((gCut + 1 : ℕ) : ℝ) * (q : ℝ) ^ 2 * (q : ℝ) ^ ((1 - (1 : ℝ) / 144 + ε / 2) * (n : ℝ)) := by
          have hrp : (q : ℝ) ^ (m0 : ℝ) * (q : ℝ) ^ (n - m0) * (q : ℝ) ^ ((-(1 : ℝ) / 144 + ε / 2) * (n : ℝ)) = (q : ℝ) ^ ((1 - (1 : ℝ) / 144 + ε / 2) * (n : ℝ)) := (by rw [← Real.rpow_natCast (q : ℝ) (n - m0), ← Real.rpow_add hqp, ← Real.rpow_add hqp]; congr 1; rw [Nat.cast_sub (by dsimp only [m] at hm0_b ⊢; omega)]; ring)
          rw [show ((q : ℝ) ^ (m0 : ℝ) * (q : ℝ) ^ ((-(1 : ℝ) / 144 + ε / 2) * (n : ℝ))) * (((gCut + 1 : ℕ) : ℝ) * (q : ℝ) ^ 2 * (q : ℝ) ^ (n - m0)) = ((gCut + 1 : ℕ) : ℝ) * (q : ℝ) ^ 2 * ((q : ℝ) ^ (m0 : ℝ) * (q : ℝ) ^ (n - m0) * (q : ℝ) ^ ((-(1 : ℝ) / 144 + ε / 2) * (n : ℝ))) by ring, hrp]
  have hcoef : ((gCut + 1 : ℕ) : ℝ) * (q : ℝ) ^ 2 + 2 * (q : ℝ) ^ 2 ≤ (q : ℝ) ^ ((ε / 2) * (n : ℝ)) := by
    have h1 := hN1 n hnN1 0 0 (Nat.zero_le n) (fun _ _ => Nat.zero_le _); simp only [one_pow, mul_one] at h1; have hg_le : ((gCut + 1 : ℕ) : ℝ) + 2 ≤ 16 * (n : ℝ) := (by exact_mod_cast (by dsimp only [gCut]; omega : gCut + 1 + 2 ≤ 16 * n)); have hq28 : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 8 := pow_le_pow_right₀ hq1 (by norm_num)
    calc ((gCut + 1 : ℕ) : ℝ) * (q : ℝ) ^ 2 + 2 * (q : ℝ) ^ 2 = (((gCut + 1 : ℕ) : ℝ) + 2) * (q : ℝ) ^ 2 := by ring
      _ ≤ (16 * (n : ℝ)) * (q : ℝ) ^ 8 := mul_le_mul hg_le hq28 (by positivity) (by positivity)
      _ ≤ (q : ℝ) ^ ((ε / 2) * (n : ℝ)) := h1
  calc |∑ p ∈ goodFib, _ + ∑ p ∈ badFib, _| ≤ |∑ p ∈ goodFib, _| + |∑ p ∈ badFib, _| := abs_add_le _ _
    _ ≤ (((gCut + 1 : ℕ) : ℝ) * (q : ℝ) ^ 2 + 2 * (q : ℝ) ^ 2) * (q : ℝ) ^ ((1 - (1 : ℝ) / 144 + ε / 2) * (n : ℝ)) := by linarith
    _ ≤ (q : ℝ) ^ ((ε / 2) * (n : ℝ)) * (q : ℝ) ^ ((1 - (1 : ℝ) / 144 + ε / 2) * (n : ℝ)) := mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = (q : ℝ) ^ ((1 - (1 : ℝ) / 144 + ε) * (n : ℝ)) := by rw [← Real.rpow_add hqp]; congr 1; ring
lemma quadPolyChar_C_mul_right {Fq : Type*} [Field Fq] [DecidableEq Fq] [Fintype Fq] {c : Fq} (hc : c ≠ 0) (A M : Fq[X]) : quadPolyChar A (C c * M) = quadPolyChar A M := by
  by_cases hM : M = 0; · subst hM; simp [quadPolyChar]
  have hc0 : C c ≠ 0 := C_ne_zero.mpr hc; unfold quadPolyChar; simp only [hM, mul_ne_zero hc0 hM, ↓reduceIte]; rw [normalizedFactors_mul hc0 hM, normalizedFactors_of_isUnit (Polynomial.isUnit_C.mpr (Ne.isUnit hc)), zero_add]
lemma epsSign_mod4 (dF : F3Poly) (hdF : dF ≠ 0) (n : ℕ) : epsSign dF n = epsSign dF (n % 4) := by
  unfold epsSign; have htri : ∀ m : ℕ, m + m * (m - 1) / 2 = m * (m + 1) / 2 := fun m => (by cases m with | zero => rfl | succ m => rw [Nat.add_sub_cancel, show (m + 1) * (m + 2) = 2 * (m + 1) + (m + 1) * m by ring, Nat.mul_add_div (by norm_num)])
  have hpar : (n + n * (n - 1) / 2 + n * dF.natDegree) % 2 = (n % 4 + n % 4 * (n % 4 - 1) / 2 + n % 4 * dF.natDegree) % 2 := (by rw [htri n, htri (n % 4)]; set q4 := n / 4; set r4 := n % 4; have h1 : n = 4 * q4 + r4 := (Nat.div_add_mod n 4).symm; have hmul : (4 * q4 + r4) * (4 * q4 + r4 + 1) = 2 * (2 * (4 * q4 ^ 2 + 2 * q4 * r4 + q4)) + r4 * (r4 + 1) := (by ring); have hmul2 : (4 * q4 + r4) * dF.natDegree = 2 * (2 * q4 * dF.natDegree) + r4 * dF.natDegree := (by ring); rw [h1, hmul, Nat.mul_add_div (by norm_num), hmul2]; omega)
  have hpow_neg1 : ∀ a : ℕ, (-1 : ℤ) ^ a = if a % 2 = 0 then 1 else -1 := fun a => by
    rw [← Nat.div_add_mod a 2, pow_add, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow, one_mul]; rcases Nat.mod_two_eq_zero_or_one a with h0 | h1; · simp [h0]
    · simp [h1]
  have hp1 : (-1 : ℤ) ^ (n + n * (n - 1) / 2 + n * dF.natDegree) = (-1 : ℤ) ^ (n % 4 + n % 4 * (n % 4 - 1) / 2 + n % 4 * dF.natDegree) := (by rw [hpow_neg1, hpow_neg1, hpar])
  have hp2 : (zmod3ToInt dF.leadingCoeff) ^ n = (zmod3ToInt dF.leadingCoeff) ^ (n % 4) := by
    have hsq : (zmod3ToInt dF.leadingCoeff) ^ 2 = 1 := zmod3ToInt_sq_of_ne_zero (leadingCoeff_ne_zero.mpr hdF)
    have hpow_m2 : ∀ a : ℕ, (zmod3ToInt dF.leadingCoeff) ^ a = if a % 2 = 0 then 1 else zmod3ToInt dF.leadingCoeff := fun a => by
      rw [← Nat.div_add_mod a 2, pow_add, pow_mul, hsq, one_pow, one_mul]; rcases Nat.mod_two_eq_zero_or_one a with h0 | h1; · simp [h0]
      · simp [h1]
    rw [hpow_m2, hpow_m2, show n % 2 = (n % 4) % 2 by omega]
  rw [hp1, hp2]
/-- **Theorem 5.1 (Unconditional Char-3 Full-Space `3^{-n/144 + ε n}` Cancellation, ALL `n mod 3`)**: Combines `Part1` / `Part3` all-mod-3 `F_0`-fiber Legendrification (`3m, 3m+1, 3m+2`) with `burgess_unconditional_F3` (`r = 6`, `α = 1/3`, `burgessSaving 6 (1/3) = 1/144`) to prove unconditional power-saving Möbius cancellation across ALL degrees `n ≥ N0` (zero analytic axioms). -/
theorem unconditional_char3_full_space_power_saving (ε : ℝ) (hε : 0 < ε) : (∀ r : ℕ, 1 ≤ r → AllMod3Lagrange.burgessSaving r (1 / 3) ≤ 1 / 144) ∧ AllMod3Lagrange.burgessSaving 6 (1 / 3) = 1 / 144 ∧ ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → |(∑ F ∈ AllMod3Lagrange.monicsFinset n, (mobiusF3 F : ℝ))| ≤ (3 : ℝ) ^ ((1 - (1 : ℝ) / 144 + ε) * (n : ℝ)) := by
  refine ⟨AllMod3Lagrange.burgessSaving_one_third_le_144, AllMod3Lagrange.burgess_r4_r6_dominance.2.2.2.2.2.2.2, ?_⟩
  have h4 : ∀ k : Fin 4, ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n →
      |(∑ F ∈ monicsFinsetFq (ZMod 3) n, if derivative F = 0 then (0 : ℝ) else (epsSign (derivative F) k.1 : ℝ) * (quadPolyChar F (derivative F) : ℝ))| ≤ (3 : ℝ) ^ ((1 - (1 : ℝ) / 144 + ε) * (n : ℝ)) := fun k => by
    obtain ⟨Nk, hNk⟩ := full_space_char3_cancellation_Fq (Fq := ZMod 3) (fun p => epsSign p.2 k.1)
      (fun _ => by unfold epsSign; rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (by unfold zmod3ToInt; split_ifs <;> norm_num)) ε hε
    exact ⟨Nk, fun n hn => by simpa only [ZMod.card, Nat.cast_ofNat] using hNk n hn⟩
  let N_all := max (max (Classical.choose (h4 0)) (Classical.choose (h4 1))) (max (Classical.choose (h4 2)) (Classical.choose (h4 3))); refine ⟨max 1 N_all, fun n hn => ?_⟩; have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn; let k : Fin 4 := ⟨n % 4, Nat.mod_lt n (by norm_num)⟩
  have hNk : Classical.choose (h4 k) ≤ n := by
    have hle : N_all ≤ n := le_trans (le_max_right _ _) hn
    match k with | ⟨0, _⟩ => exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hle | ⟨1, _⟩ => exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hle | ⟨2, _⟩ => exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hle | ⟨3, _⟩ => exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hle
  have hmain := Classical.choose_spec (h4 k) n hNk
  have hsum_eq : ∑ F ∈ AllMod3Lagrange.monicsFinset n, (mobiusF3 F : ℝ) = ∑ F ∈ monicsFinsetFq (ZMod 3) n, if derivative F = 0 then (0 : ℝ) else (epsSign (derivative F) k.1 : ℝ) * (quadPolyChar F (derivative F) : ℝ) := by
    rw [monicsFinsetFq_eq_F3]; refine Finset.sum_congr rfl fun F hF => ?_; rcases AllMod3Lagrange.mem_monicsFinset.mp hF with ⟨hFm, hFd⟩; split_ifs with hd0
    · have hns : ¬ Squarefree F := by
        rw [squarefree_iff_isCoprime_deriv, hd0, isCoprime_zero_right]; intro hu; have := natDegree_eq_zero_of_isUnit hu; omega
      unfold mobiusF3; simp [hns]
    · have hleg := unfactored_legendrification hFm hd0; rw [hFd, epsSign_mod4 (derivative F) hd0 n] at hleg; have hlc : (derivative F).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hd0
      have hjac_norm : jacobiF3 F (derivative F) = quadPolyChar F (derivative F) := (by have h1 : jacobiF3 F (derivative F) = jacobiF3 F (monicNorm (derivative F)) := (by unfold monicNorm; rw [jacobiF3_C_mul_right (inv_ne_zero hlc)]); have h2' : quadPolyChar F (derivative F) = quadPolyChar F (monicNorm (derivative F)) := (by unfold monicNorm; rw [quadPolyChar_C_mul_right (inv_ne_zero hlc)]); rw [h1, h2', jacobiF3_eq_quadPolyChar (monicNorm_monic hd0)]); rw [hleg, hjac_norm]; push_cast; rfl
  rwa [hsum_eq]
/-- Centered `F_0`-ball Burgess theorem over `F_3[T]` (`polyBallFq c L0`). -/
theorem burgess_centered_ball_F3 {M Γ c : F3Poly} {D L0 r : ℕ} (hMm : M.Monic) (hMsf : Squarefree M) (hMd : M.natDegree = D) (hr : 1 ≤ r) (hD0 : 1 ≤ D) (hL0_lo : D / (2 * r) + 1 ≤ L0) (hL0_hi : 2 * L0 - D / (2 * r) ≤ D) (hlarge : 3 ^ ((L0 - D / (2 * r)) / 2 + 1) + D ≤ 3 ^ (L0 - D / (2 * r)) / 2) : let α : ℚ := (L0 : ℚ) / (D : ℚ)
    let C_r : ℝ := (AllMod3Lagrange.doubleFactorialOdd r : ℝ) + (4 * r : ℝ)
    |(∑ v ∈ polyBallFq c L0, (jacobiF3 (v + Γ) M : ℝ))| ^ (2 * r) ≤ (8 * (L0 : ℝ) * (3 : ℝ) ^ (r + 1) * C_r ^ (normalizedFactors M).toFinset.card) * ((3 : ℝ) ^ L0) ^ (2 * r) * (3 : ℝ) ^ (-(2 * (r : ℝ) * (AllMod3Lagrange.burgessSaving r α : ℝ) * (D : ℝ))) := by
  have hsh : ∑ v ∈ polyBallFq c L0, (jacobiF3 (v + Γ) M : ℝ) = ∑ v ∈ AllMod3Lagrange.monicsFinset L0, (jacobiF3 (v + (Γ + c - X ^ L0)) M : ℝ) := (by have h2 : ∑ v ∈ polyBallFq c L0, jacobiF3 (v + Γ) M = ∑ v ∈ AllMod3Lagrange.monicsFinset L0, jacobiF3 (v + (Γ + c - X ^ L0)) M := (by simpa only [← jacobiF3_eq_quadPolyChar hMm, monicsFinsetFq_eq_F3] using sum_polyBallFq_eq_monics c Γ M L0); exact_mod_cast h2); rw [hsh]; exact burgess_unconditional_F3 (Γ := Γ + c - X ^ L0) hMm hMsf hMd hr hD0 hL0_lo hL0_hi hlarge
/-- **Theorem 5.2 (Short Cube-Ball Binary Goldbach `L > 7n/8` & Centered `F_0`-Ball Cancellation)**: Combines `burgess_centered_ball_F3` (`r = 6`, `3 * α_crit(6) = 7/8`), `Part1.crt_goldbach_noncube_f0`, `Part1.crt_goldbach_cube_f1`, and `Part3.twin_goldbach_bijection`. -/
theorem unconditional_char3_cube_ball_goldbach : (3 * AllMod3Lagrange.burgessAlphaCrit 6 = 7 / 8 ∧ ∀ n : ℕ, 2 ≤ n → AllMod3Lagrange.goldbachCount_2Xn n = 2 * AllMod3Lagrange.twinCount n) ∧ (∀ {F1 F2 c : F3Poly} {m L0 D : ℕ}, 0 < m → F1.degree < (m : WithBot ℕ) → F2.degree < (m : WithBot ℕ) → IsCoprime F1 F2 → IsCoprime (1 - F1) (-F2) → Fprime F1 F2 ≠ 0 → Fprime (1 - F1) (-F2) ≠ 0 → (∀ F0 ∈ polyBallFq c L0, F0.Monic ∧ F0.natDegree = m) → (monicNorm (Fprime F1 F2 * Fprime (1 - F1) (-F2))).natDegree = D → 1 ≤ D → D / 12 + 1 ≤ L0 → 2 * L0 - D / 12 ≤ D →
      3 ^ ((L0 - D / 12) / 2 + 1) + D ≤ 3 ^ (L0 - D / 12) / 2 →
      let M := monicNorm (Fprime F1 F2 * Fprime (1 - F1) (-F2)); let C6 : ℝ := (AllMod3Lagrange.doubleFactorialOdd 6 : ℝ) + 24
      |(∑ F0 ∈ polyBallFq c L0, (mobiusF3 (f3Combine F0 F1 F2) * mobiusF3 (2 * X ^ (3 * m) + X - f3Combine F0 F1 F2) : ℝ))| ^ 12 ≤ (8 * (L0 : ℝ) * (3 : ℝ) ^ 7 * C6 ^ (normalizedFactors M).toFinset.card) * ((3 : ℝ) ^ L0) ^ 12 * (3 : ℝ) ^ (-(12 * (AllMod3Lagrange.burgessSaving 6 ((L0 : ℚ) / (D : ℚ)) : ℝ) * (D : ℝ)))) := by
  refine ⟨⟨AllMod3Lagrange.burgess_box_exponent_ladder.2.1, fun _ hn => AllMod3Lagrange.twin_goldbach_bijection hn⟩, ?_⟩; intro F1 F2 c m L0 D hm h1 h2 hcop1 hcop2 hFp0 hFp1 hball_m hMd hD0 hL0_lo hL0_hi hlarge; set M_raw := Fprime F1 F2 * Fprime (1 - F1) (-F2); set M := monicNorm M_raw; have hMraw0 : M_raw ≠ 0 := mul_ne_zero hFp0 hFp1; have hMm : M.Monic := monicNorm_monic hMraw0; have hcopF : IsCoprime (Fprime F1 F2) (Fprime (1 - F1) (-F2)) := ⟨1, 1, by unfold Fprime; rw [poly_sub_cube]; ring⟩
  have hMsf : Squarefree M := by
    have hsf_raw : Squarefree M_raw := squarefree_mul_iff.mpr ⟨hcopF.isRelPrime, isCoprime_deriv_Fprime hcop1, isCoprime_deriv_Fprime hcop2⟩; have hunit : IsUnit (C M_raw.leadingCoeff⁻¹ : F3Poly) := Polynomial.isUnit_C.mpr (Ne.isUnit (inv_ne_zero (leadingCoeff_ne_zero.mpr hMraw0))); have hcop_u : IsCoprime (C M_raw.leadingCoeff⁻¹ : F3Poly) M_raw := ⟨C M_raw.leadingCoeff, 0, by rw [zero_mul, add_zero, ← map_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hMraw0), map_one]⟩; exact squarefree_mul_iff.mpr ⟨hcop_u.isRelPrime, hunit.squarefree, hsf_raw⟩
  obtain ⟨R, hR⟩ := crt_goldbach_noncube_f0 hm h1 h2 hcop1 hcop2 hFp0 hFp1; set sgn : ℤ := (-1 : ℤ) ^ (Fprime (1 - F1) (-F2)).natDegree * epsSign (Fprime F1 F2) (3 * m) * epsSign (Fprime (1 - F1) (-F2)) (3 * m)
  have hsgn_abs : |(sgn : ℝ)| = 1 := by
    have he1 : ∀ dF : F3Poly, dF ≠ 0 → |(epsSign dF (3 * m) : ℝ)| = 1 := fun dF hdF => by
      unfold epsSign; push_cast; rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow]; have hsq : (zmod3ToInt dF.leadingCoeff : ℝ) ^ 2 = 1 := (by exact_mod_cast zmod3ToInt_sq_of_ne_zero (leadingCoeff_ne_zero.mpr hdF)); have h1' : |(zmod3ToInt dF.leadingCoeff : ℝ)| = 1 := (by nlinarith [sq_abs (zmod3ToInt dF.leadingCoeff : ℝ), abs_nonneg (zmod3ToInt dF.leadingCoeff : ℝ)])
      rw [h1', one_pow]
    dsimp only [sgn]; push_cast; rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, he1 _ hFp0, he1 _ hFp1, mul_one]
  have hrew : |(∑ F0 ∈ polyBallFq c L0, (mobiusF3 (f3Combine F0 F1 F2) * mobiusF3 (2 * X ^ (3 * m) + X - f3Combine F0 F1 F2) : ℝ))| =
      |(∑ F0 ∈ polyBallFq c L0, (jacobiF3 (F0 + (-R)) M : ℝ))| := by
    have hsum : ∑ F0 ∈ polyBallFq c L0, (mobiusF3 (f3Combine F0 F1 F2) * mobiusF3 (2 * X ^ (3 * m) + X - f3Combine F0 F1 F2) : ℝ) = (sgn : ℝ) * ∑ F0 ∈ polyBallFq c L0, (jacobiF3 (F0 + (-R)) M : ℝ) := (by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun F0 hF0 => ?_; have hball := hball_m F0 hF0; have hjacM : jacobiF3 (F0 - R) M_raw = jacobiF3 (F0 + (-R)) M := (by rw [sub_eq_add_neg]; unfold M monicNorm; rw [jacobiF3_C_mul_right (inv_ne_zero (leadingCoeff_ne_zero.mpr hMraw0))]); rw [← hjacM]; exact_mod_cast hR F0 hball.1 hball.2); rw [hsum, abs_mul, hsgn_abs, one_mul]
  rw [hrew]
  simpa only [show (2 : ℕ) * 6 = 12 by norm_num, show (6 : ℕ) + 1 = 7 by norm_num, show (4 : ℝ) * (6 : ℕ) = 24 by norm_num, show (2 : ℝ) * (6 : ℕ) = 12 by norm_num] using
    burgess_centered_ball_F3 (Γ := -R) (c := c) (r := 6) hMm hMsf hMd (by norm_num) hD0 hL0_lo hL0_hi hlarge
/-- Skewed `k`-point Frobenius-3 box density `β_k(r) = 1/3 + (2/3) * min(1, 4r / (3 k (r + 1)))`. -/
def skewedBeta (k r : ℕ) : ℚ := 1 / 3 + (2 / 3) * min 1 ((4 * (r : ℚ)) / (3 * (k : ℚ) * ((r : ℚ) + 1)))
/-- **Theorem 5.3 (Unconditional Skewed `k`-Point Chowla `k = 1..6`, Trinity CRT & `T^1`-Only `3m+1`)**: Proves exact density ladder `β_1..β_6 = (1, 5/7, 37/63, 11/21, 17/35, 29/63)` at `r = 6`, general `k`-point `F_0`-fiber CRT linearization & unconditional Burgess cancellation, plus direct `T^1`-only `3m+1` link. -/
theorem unconditional_char3_skewed_k_pt : (skewedBeta 1 6 = 1 ∧ skewedBeta 2 6 = 5 / 7 ∧ skewedBeta 3 6 = 37 / 63 ∧ skewedBeta 4 6 = 11 / 21 ∧ skewedBeta 5 6 = 17 / 35 ∧ skewedBeta 6 6 = 29 / 63) ∧ (skewedBeta 1 4 = 1 ∧ skewedBeta 2 4 = 31 / 45 ∧ skewedBeta 3 4 = 77 / 135 ∧ skewedBeta 4 4 = 23 / 45 ∧ skewedBeta 5 4 = 107 / 225 ∧ skewedBeta 6 4 = 61 / 135) ∧ (∀ {F0 F1 : F3Poly}, F1.Monic → X ∣ F0 → ¬(X ∣ F1) → X ∣ B0 F0 F1 ∧ ¬(X ^ 2 ∣ B0 F0 F1)) ∧ (∀ {k m D : ℕ} (M_f : Fin k → F3Poly) (r_f : Fin k → F3Poly), (∀ j, (M_f j).Monic) → (∀ j, Squarefree (M_f j)) →
      (∀ i j, i ≠ j → IsCoprime (M_f i) (M_f j)) →
      (∏ j : Fin k, M_f j).natDegree = D →
      1 ≤ D → D / 12 + 1 ≤ m → 2 * m - D / 12 ≤ D →
      3 ^ ((m - D / 12) / 2 + 1) + D ≤ 3 ^ (m - D / 12) / 2 →
      let M := ∏ j : Fin k, M_f j; let C6 : ℝ := (AllMod3Lagrange.doubleFactorialOdd 6 : ℝ) + 24
      |(∑ F0 ∈ AllMod3Lagrange.monicsFinset m, ∏ j : Fin k, (jacobiF3 (F0 - r_f j) (M_f j) : ℝ))| ^ 12 ≤ (8 * (m : ℝ) * (3 : ℝ) ^ 7 * C6 ^ (normalizedFactors M).toFinset.card) * ((3 : ℝ) ^ m) ^ 12 * (3 : ℝ) ^ (-(12 * (AllMod3Lagrange.burgessSaving 6 ((m : ℚ) / (D : ℚ)) : ℝ) * (D : ℝ)))) := by
  refine ⟨by unfold skewedBeta; norm_num, by unfold skewedBeta; norm_num, fun h1m hX0 hX1 => AllMod3Lagrange.three_m1_B0_X_exact_pow_one h1m hX0 hX1, ?_⟩; intro k m D M_f r_f hMm hMsf hcop hMd hD0 hm_lo hm_hi hlarge
  have hcrt : ∀ (s : Finset (Fin k)), (∏ j ∈ s, M_f j).Monic ∧ Squarefree (∏ j ∈ s, M_f j) ∧ ∃ R : F3Poly, ∀ Y : F3Poly, ∏ j ∈ s, jacobiF3 (Y - r_f j) (M_f j) = jacobiF3 (Y - R) (∏ j ∈ s, M_f j) := fun s => by
    induction s using Finset.induction_on with | empty => exact ⟨monic_one, squarefree_one, ⟨0, fun Y => by simp [jacobiF3_one_right]⟩⟩ | insert a t ha ih => rcases ih with ⟨htm, htsf, R_t, hRt⟩; have hcop_at : IsCoprime (M_f a) (∏ j ∈ t, M_f j) := IsCoprime.prod_right fun j hj => hcop a j (fun h => ha (h ▸ hj)); obtain ⟨R, hR⟩ := crt_linearize_two (hMm a).ne_zero htm.ne_zero hcop_at (r_f a) R_t; rw [Finset.prod_insert ha]; exact ⟨(hMm a).mul htm, squarefree_mul_iff.mpr ⟨hcop_at.isRelPrime, hMsf a, htsf⟩, ⟨R, fun Y => by rw [Finset.prod_insert ha, hRt Y, hR Y]⟩⟩
  rcases hcrt Finset.univ with ⟨hM_mon, hM_sf, R, hR⟩; have hrew : ∑ F0 ∈ AllMod3Lagrange.monicsFinset m, ∏ j : Fin k, (jacobiF3 (F0 - r_f j) (M_f j) : ℝ) = ∑ F0 ∈ AllMod3Lagrange.monicsFinset m, (jacobiF3 (F0 + (-R)) (∏ j : Fin k, M_f j) : ℝ) := Finset.sum_congr rfl fun F0 _ => by rw [← sub_eq_add_neg]; exact_mod_cast hR F0
  rw [hrew]
  simpa only [show (2 : ℕ) * 6 = 12 by norm_num, show (6 : ℕ) + 1 = 7 by norm_num, show (4 : ℝ) * (6 : ℕ) = 24 by norm_num, show (2 : ℝ) * (6 : ℕ) = 12 by norm_num] using
    burgess_unconditional_F3 (Γ := -R) (r := 6) hM_mon hM_sf hMd (by norm_num) hD0 hm_lo hm_hi hlarge
lemma exists_F9_field : ∃ (Fq : Type) (_ : Field Fq) (_ : DecidableEq Fq) (_ : Fintype Fq) (_ : CharP Fq 3), Fintype.card Fq = 9 := by let _ : Fintype (GaloisField 3 2) := Fintype.ofFinite (GaloisField 3 2); have hcard : Fintype.card (GaloisField 3 2) = 9 := (by have h := GaloisField.card 3 2 (by norm_num); rwa [Nat.card_eq_fintype_card] at h); exact ⟨GaloisField 3 2, inferInstance, Classical.decEq _, inferInstance, inferInstance, hcard⟩
lemma isSquare_neg_one_F9 {Fq : Type*} [Field Fq] [Fintype Fq] [CharP Fq 3] (hcard : Fintype.card Fq = 9) : IsSquare (-1 : Fq) := by have h2 : (2 : Fq) ≠ 0 := fun h => one_ne_zero (by have h3 : (3 : Fq) = 0 := CharP.cast_eq_zero Fq 3; linear_combination h3 - h : (1 : Fq) = 0); rw [FiniteField.isSquare_iff (UniversalWeil.ringChar_ne_two h2) (neg_ne_zero.mpr one_ne_zero), hcard]; norm_num
lemma quadChar_neg_one_F9 {Fq : Type*} [Field Fq] [Fintype Fq] [CharP Fq 3] (hcard : Fintype.card Fq = 9) : UniversalWeil.quadChar (-1 : Fq) = 1 := by unfold UniversalWeil.quadChar; simp [neg_ne_zero.mpr one_ne_zero, isSquare_neg_one_F9 hcard]
/-- Zero-sign property over `F_9[T]`: `(-1)` is a square in every `AdjoinRoot P` over `F_9`, so `quadPolyChar (-A) M = quadPolyChar A M` identically with ZERO degree signs! -/
theorem quadPolyChar_neg_left_F9 {Fq : Type*} [Field Fq] [DecidableEq Fq] [Fintype Fq] [CharP Fq 3] (hcard : Fintype.card Fq = 9) (A M : Fq[X]) : quadPolyChar (-A) M = quadPolyChar A M := by
  have h2 : (2 : Fq) ≠ 0 := fun h => one_ne_zero (by have h3 : (3 : Fq) = 0 := CharP.cast_eq_zero Fq 3; linear_combination h3 - h : (1 : Fq) = 0); rw [show -A = (-1 : Fq[X]) * A by ring, quadPolyChar_mul_left h2]
  have hneg1 : quadPolyChar (-1 : Fq[X]) M = if M = 0 then 0 else 1 := by
    by_cases hM : M = 0; · subst hM; simp [quadPolyChar]
    unfold quadPolyChar; simp only [hM, ↓reduceIte]
    have haux : ∀ s : Multiset Fq[X], (∀ P ∈ s, Irreducible P) → (s.map fun P => if hPi : Irreducible P then let _ : Fact (Irreducible P) := ⟨hPi⟩; UniversalWeil.quadChar (AdjoinRoot.mk P (-1 : Fq[X])) else 0).prod = 1 := fun s hs => by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons P t ih => have hPi := hs P (Multiset.mem_cons_self P t); rw [Multiset.map_cons, Multiset.prod_cons, ih fun Q hQ => hs Q (Multiset.mem_cons_of_mem hQ), mul_one]; simp only [hPi, ↓reduceDIte]; have : Fact (Irreducible P) := ⟨hPi⟩; rcases isSquare_neg_one_F9 hcard with ⟨i, hi⟩; have hsqP : IsSquare (-1 : AdjoinRoot P) := ⟨AdjoinRoot.mk P (C i), by rw [← map_mul, ← map_mul, ← hi, map_neg, map_one, map_neg, map_one]⟩; rw [map_neg, map_one]; unfold UniversalWeil.quadChar; simp [neg_ne_zero.mpr one_ne_zero, hsqP]
    exact haux _ fun P hP => irreducible_of_normalized_factor P hP
  by_cases hM : M = 0; · subst hM; simp [quadPolyChar]
  · simp [hneg1, hM]
/-- **Theorem 5.4 (Unconditional `F_9[T]` Zero-Sign `q = 9 ≡ 1 (mod 4)` `9^{-n/144 + ε n}` Lift)**: Establishes for ANY `F_9` (`|Fq| = 9`, `char 3`, realized by `exists_F9_field`): (1) zero Stickelberger/QR quadratic signs (`IsSquare (-1)`, `quadPolyChar (-A) M = quadPolyChar A M`, `(-1)^((9-1)/2 * k) = 1`); (2) exact base-3 equivalence `9^{-1/144} = 3^{-1/72}`; and (3) unconditional full-space `9^{(1 - 1/144 + ε) n}` cancellation over ALL `F ∈ M_n(F_9[T])` across ALL `n mod 3`. -/
theorem unconditional_F9_zero_sign_lift {Fq : Type*} [Field Fq] [DecidableEq Fq] [Fintype Fq] [CharP Fq 3] (hcard : Fintype.card Fq = 9) (ε : ℝ) (hε : 0 < ε) : (IsSquare (-1 : Fq) ∧ UniversalWeil.quadChar (-1 : Fq) = 1 ∧ (∀ k : ℕ, (-1 : ℤ) ^ ((9 - 1) / 2 * k) = 1) ∧ (∀ A M : Fq[X], quadPolyChar (-A) M = quadPolyChar A M)) ∧ (9 : ℝ) ^ (-(1 : ℝ) / 144) = (3 : ℝ) ^ (-(1 : ℝ) / 72) ∧ ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → |(∑ F ∈ monicsFinsetFq Fq n, if derivative F = 0 then (0 : ℝ) else (quadPolyChar F (derivative F) : ℝ))| ≤ (9 : ℝ) ^ ((1 - (1 : ℝ) / 144 + ε) * (n : ℝ)) := by
  refine ⟨⟨isSquare_neg_one_F9 hcard, quadChar_neg_one_F9 hcard, fun k => by rw [show (9 - 1) / 2 * k = 2 * (2 * k) by ring, pow_mul]; norm_num, quadPolyChar_neg_left_F9 hcard⟩, ?_, ?_⟩; · rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  · obtain ⟨N0, hN0⟩ := full_space_char3_cancellation_Fq (Fq := Fq) (fun _ => 1) (fun _ => by norm_num) ε hε; exact ⟨N0, fun n hn => by simpa only [hcard, Nat.cast_ofNat, Int.cast_one, one_mul] using hN0 n hn⟩
end BridgeB4
end
end Char3Chowla.Unconditional
