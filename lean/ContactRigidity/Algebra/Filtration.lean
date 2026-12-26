-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Algebra.Balanced

/-!
# Leading coefficients in the ring of formal times

Products and polynomial values with respect to the filtration by exponents, and the second order
expansion of a polynomial modulo the square of an ideal.
-/

@[expose] public section

open MvPolynomial
open scoped NNReal

namespace ContactRigidity

variable {𝕜 : Type*} [CommRing 𝕜]

theorem filIdeal_anti (c : ℝ≥0) {e e' : ℝ≥0} (h : e ≤ e') : filIdeal 𝕜 c e' ≤ filIdeal 𝕜 c e :=
  fun _ hf a ha hae => hf a ha (hae.trans_le h)

theorem filIdeal_le_highIdeal' {c b e : ℝ≥0} (hbc : b ≤ c) (h : b < e) :
    filIdeal 𝕜 c e ≤ highIdeal 𝕜 b :=
  fun _ hf a ha => hf a (ha.trans hbc) (ha.trans_lt h)

theorem highIdeal_anti {b c : ℝ≥0} (hbc : b ≤ c) : highIdeal 𝕜 c ≤ highIdeal 𝕜 b :=
  fun _ hf a ha => hf a (ha.trans hbc)

theorem mul_mem_filIdeal {c e e' : ℝ≥0} {f g : TimeRing 𝕜} (hf : f ∈ filIdeal 𝕜 c e)
    (hg : g ∈ filIdeal 𝕜 c e') : f * g ∈ filIdeal 𝕜 c (e + e') := by
  classical
  intro a ha hae
  rw [AddMonoidAlgebra.coeff_mul]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  dsimp only
  split_ifs with hxy
  · have hya : y ≤ a := hxy ▸ le_add_of_nonneg_left (by positivity)
    have hxa : x ≤ a := hxy ▸ le_add_of_nonneg_right (by positivity)
    by_cases hx : x < e
    · rw [hf x (hxa.trans ha) hx, zero_mul]
    · have hy : y < e' := by
        by_contra hcon
        exact absurd hae (not_lt.2 (hxy ▸ add_le_add (not_lt.1 hx) (not_lt.1 hcon)))
      rw [hg y (hya.trans ha) hy, mul_zero]
  · rfl

theorem tpow_mem_filIdeal (c r : ℝ≥0) (f : TimeRing 𝕜) : tpow 𝕜 r * f ∈ filIdeal 𝕜 c r := by
  simpa using tpow_mul_mem_filIdeal (c := c) (e := 0) (le_refl r) (mem_filIdeal_zero c f)

/-- The constant term as a ring homomorphism. -/
noncomputable def constTerm (𝕜 : Type*) [CommRing 𝕜] : TimeRing 𝕜 →+* 𝕜 where
  toFun f := f.coeff 0
  map_zero' := rfl
  map_one' := by simp [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]
  map_add' f g := by simp
  map_mul' f g := by
    classical
    rw [AddMonoidAlgebra.coeff_mul]
    simp only [add_eq_zero]
    rw [Finsupp.sum, Finset.sum_eq_single 0]
    · rw [Finsupp.sum, Finset.sum_eq_single 0]
      · simp
      · intro y _ hy; simp [hy]
      · intro hy; simp [Finsupp.notMem_support_iff.1 hy]
    · intro x _ hx
      exact Finset.sum_eq_zero fun y _ => by simp [hx]
    · intro hx
      exact Finset.sum_eq_zero fun y _ => by simp [Finsupp.notMem_support_iff.1 hx]

theorem constTerm_apply (f : TimeRing 𝕜) : constTerm 𝕜 f = f.coeff 0 := rfl

theorem coeff_tpow_mul_self (r : ℝ≥0) (f : TimeRing 𝕜) :
    (tpow 𝕜 r * f).coeff r = constTerm 𝕜 f := by
  have := AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (x := f) (r := (1 : 𝕜)) (m := r) (m₁ := r)
    (m₂ := 0) (fun m' _ => by simp)
  simpa [tpow, constTerm_apply] using this

theorem coeff_tpow_mul_of_lt {r e : ℝ≥0} (h : e < r) (f : TimeRing 𝕜) :
    (tpow 𝕜 r * f).coeff e = 0 :=
  tpow_mem_filIdeal e r f e le_rfl h

theorem tpow_add (r s : ℝ≥0) : tpow 𝕜 (r + s) = tpow 𝕜 r * tpow 𝕜 s := by
  simp [tpow, AddMonoidAlgebra.single_mul_single]

theorem tpow_zero : tpow 𝕜 0 = 1 := rfl

theorem tpow_pow (r : ℝ≥0) (k : ℕ) : tpow 𝕜 r ^ k = tpow 𝕜 ((k : ℝ≥0) * r) := by
  induction k with
  | zero => simp [tpow_zero]
  | succ k ih => rw [pow_succ, ih, ← tpow_add]; congr 1; push_cast; ring

theorem prod_tpow {ι : Type*} (s : Finset ι) (r : ι → ℝ≥0) :
    ∏ i ∈ s, tpow 𝕜 (r i) = tpow 𝕜 (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tpow_zero]
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, tpow_add]

variable {ι : Type*} [Fintype ι]

/-- The value of a polynomial on dilated arguments, monomial by monomial. -/
theorem aeval_dil_eq (w : ι → ℝ≥0) (x : ι → TimeRing 𝕜) (P : MvPolynomial ι 𝕜) :
    aeval (dil w x) P = ∑ m ∈ P.support,
      tpow 𝕜 (monWeight w m) * (algebraMap 𝕜 (TimeRing 𝕜) (P.coeff m) * ∏ i, x i ^ m i) := by
  rw [aeval_def, eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [dil, mul_pow, Finset.prod_mul_distrib, tpow_pow, prod_tpow, monWeight]
  ring

theorem aeval_dil_mem {c e : ℝ≥0} {w : ι → ℝ≥0} {P : MvPolynomial ι 𝕜} (hP : AtLeast w e P)
    (x : ι → TimeRing 𝕜) : aeval (dil w x) P ∈ filIdeal 𝕜 c e := by
  rw [aeval_dil_eq]
  refine Ideal.sum_mem _ fun m hm => filIdeal_anti c (hP m ?_) (tpow_mem_filIdeal c _ _)
  exact MvPolynomial.mem_support_iff.1 hm

theorem constTerm_algebraMap (z : 𝕜) : constTerm 𝕜 (algebraMap 𝕜 (TimeRing 𝕜) z) = z := by
  simp [constTerm_apply, AddMonoidAlgebra.coeff_single]

theorem coeff_aeval_dil {b : ℝ≥0} {w : ι → ℝ≥0} {P : MvPolynomial ι 𝕜} (hP : AtLeast w b P)
    (x : ι → TimeRing 𝕜) : (aeval (dil w x) P).coeff b =
      ∑ m ∈ P.support with monWeight w m = b, P.coeff m * ∏ i, constTerm 𝕜 (x i) ^ m i := by
  classical
  rw [aeval_dil_eq, Finset.sum_filter]
  rw [AddMonoidAlgebra.coeff_sum, sum_apply]
  refine Finset.sum_congr rfl fun m hm => ?_
  split_ifs with h
  · rw [h, coeff_tpow_mul_self, map_mul, constTerm_algebraMap, map_prod]
    simp only [map_pow]
  · exact coeff_tpow_mul_of_lt
      (lt_of_le_of_ne (hP m (MvPolynomial.mem_support_iff.1 hm)) (Ne.symm h)) _

omit [Fintype ι] in
/-- The constant term of a polynomial value on arguments without constant term. -/
theorem constTerm_aeval_dil {w : ι → ℝ≥0} (hw : ∀ i, 0 < w i) (x : ι → TimeRing 𝕜)
    (P : MvPolynomial ι 𝕜) : constTerm 𝕜 (aeval (dil w x) P) = constantCoeff P := by
  have h0 : ∀ i, constTerm 𝕜 (dil w x i) = 0 := fun i => coeff_tpow_mul_of_lt (hw i) _
  induction P using MvPolynomial.induction_on with
  | C z => rw [aeval_C, constTerm_algebraMap, constantCoeff_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, h0, constantCoeff_X, mul_zero]

omit [Fintype ι] in
theorem constantCoeff_pderiv [DecidableEq ι] (F : MvPolynomial ι 𝕜) (i : ι) :
    constantCoeff (pderiv i F) = linPart F i := by
  rw [constantCoeff_eq, coeff_pderiv]; simp [linPart]

/-- The constant terms of a critical pair are the opposite linear coefficients. -/
theorem IsCritMod.constTerm_left {c : ℝ≥0} {w : ι → ℝ≥0} (hw : ∀ i, 0 < w i)
    {F G : MvPolynomial ι 𝕜} {a u : ι → TimeRing 𝕜} (h : IsCritMod c w F G a u) (i : ι) :
    constTerm 𝕜 (a i) = linPart F i := by
  classical
  have h1 := h.left i 0 (by positivity)
  rw [← constTerm_apply, map_sub, sub_eq_zero] at h1
  rw [h1, constTerm_aeval_dil hw, constantCoeff_pderiv]

theorem IsCritMod.constTerm_right {c : ℝ≥0} {w : ι → ℝ≥0} (hw : ∀ i, 0 < w i)
    {F G : MvPolynomial ι 𝕜} {a u : ι → TimeRing 𝕜} (h : IsCritMod c w F G a u) (i : ι) :
    constTerm 𝕜 (u i) = linPart G i := by
  classical
  have h1 := h.right i 0 (by positivity)
  rw [← constTerm_apply, map_sub, sub_eq_zero] at h1
  rw [h1, constTerm_aeval_dil hw, constantCoeff_pderiv]

/-- Second order expansion of a polynomial modulo the square of an ideal. -/
theorem aeval_sub_sub_sum_mem {A : Type*} [CommRing A] [Algebra 𝕜 A] (I : Ideal A)
    {x y : ι → A} (h : ∀ i, x i - y i ∈ I) (P : MvPolynomial ι 𝕜) :
    aeval x P - aeval y P - ∑ i, (x i - y i) * aeval y (pderiv i P) ∈ I * I := by
  classical
  induction P using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq =>
    have : aeval x (p + q) - aeval y (p + q) - ∑ i, (x i - y i) * aeval y (pderiv i (p + q)) =
        (aeval x p - aeval y p - ∑ i, (x i - y i) * aeval y (pderiv i p)) +
        (aeval x q - aeval y q - ∑ i, (x i - y i) * aeval y (pderiv i q)) := by
      simp only [map_add, mul_add, Finset.sum_add_distrib]; ring
    rw [this]; exact Ideal.add_mem _ hp hq
  | mul_X p j hp =>
    have h1 : ∑ i, (x i - y i) * aeval y (pderiv i (p * X j)) =
        (∑ i, (x i - y i) * aeval y (pderiv i p)) * y j + (x j - y j) * aeval y p := by
      have h2 : ∀ i, (x i - y i) * aeval y (pderiv i (p * X j)) =
          (x i - y i) * aeval y (pderiv i p) * y j +
            (if i = j then (x j - y j) * aeval y p else 0) := by
        intro i
        rw [Derivation.leibniz]
        by_cases hij : i = j
        · subst hij; simp; ring
        · simp [hij, pderiv_X_of_ne (Ne.symm hij)]; ring
      simp only [h2, Finset.sum_add_distrib, ← Finset.sum_mul]
      simp
    have h3 : aeval x (p * X j) - aeval y (p * X j) - ∑ i,
        (x i - y i) * aeval y (pderiv i (p * X j))
        = (aeval x p - aeval y p - ∑ i, (x i - y i) * aeval y (pderiv i p)) * y j
          + (aeval x p - aeval y p) * (x j - y j) := by
      rw [h1]; simp only [map_mul, aeval_X]; ring
    rw [h3]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp)
      (Ideal.mul_mem_mul (aeval_sub_mem I h p) (h j))

theorem monWeight_add_single [DecidableEq ι] (w : ι → ℝ≥0) (m : ι →₀ ℕ) (i : ι) :
    monWeight w (m + Finsupp.single i 1) = monWeight w m + w i := by
  simp only [monWeight, add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · simp

theorem atLeast_pderiv {w : ι → ℝ≥0} {b : ℝ≥0} {F : MvPolynomial ι 𝕜} (hF : AtLeast w b F)
    (i : ι) : AtLeast w (b - w i) (pderiv i F) := by
  classical
  intro m hm
  rw [coeff_pderiv] at hm
  have := hF _ (left_ne_zero_of_mul hm)
  rw [monWeight_add_single] at this
  exact tsub_le_iff_right.2 this

end ContactRigidity
