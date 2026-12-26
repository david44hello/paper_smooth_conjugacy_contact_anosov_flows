-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Local.WeightBasis
public import ContactRigidity.Analysis.UnitSeq

/-!
# The linearized conjugacy equation on polynomials

For a matrix `Λ` whose blocks have the rates `exp (-w)` the operator
`χ (σ, u) ↦ χ (Λᵀ σ, u) - χ (σ, Λ u)` is invertible on the polynomials whose monomials have a fixed
nonzero difference of weights. So each homogeneous polynomial can be made balanced.
-/

@[expose] public section

open MvPolynomial Filter Topology

namespace ContactRigidity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The substitution `σ ↦ Λᵀ σ`. -/
noncomputable def subFst (Λ : Matrix ι ι ℝ) :
    MvPolynomial (ι ⊕ ι) ℝ →ₐ[ℝ] MvPolynomial (ι ⊕ ι) ℝ :=
  aeval (Sum.elim (fun i => ∑ j, C (Λ j i) * X (.inl j)) fun i => X (.inr i))

/-- The substitution `u ↦ Λ u`. -/
noncomputable def subSnd (Λ : Matrix ι ι ℝ) :
    MvPolynomial (ι ⊕ ι) ℝ →ₐ[ℝ] MvPolynomial (ι ⊕ ι) ℝ :=
  aeval (Sum.elim (fun i => X (.inl i)) fun i => ∑ j, C (Λ i j) * X (.inr j))

theorem eval_aeval_eq {σ τ : Type*} (f : σ → MvPolynomial τ ℝ) (p : MvPolynomial σ ℝ) (x : τ → ℝ) :
    eval x (aeval f p) = eval (fun j => eval x (f j)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

omit [DecidableEq ι] in
theorem eval_subFst (Λ : Matrix ι ι ℝ) (p : MvPolynomial (ι ⊕ ι) ℝ) (a b : ι → ℝ) :
    eval (Sum.elim a b) (subFst Λ p) = eval (Sum.elim (Λ.transpose.mulVec a) b) p := by
  rw [subFst, eval_aeval_eq]
  congr 2
  funext j
  rcases j with j | j <;> simp [Matrix.mulVec, dotProduct]

omit [DecidableEq ι] in
theorem eval_subSnd (Λ : Matrix ι ι ℝ) (p : MvPolynomial (ι ⊕ ι) ℝ) (a b : ι → ℝ) :
    eval (Sum.elim a b) (subSnd Λ p) = eval (Sum.elim a (Λ.mulVec b)) p := by
  rw [subSnd, eval_aeval_eq]
  congr 2
  funext j
  rcases j with j | j <;> simp [Matrix.mulVec, dotProduct]

/-- Substitution of weighted homogeneous polynomials of the right weights. -/
theorem isWeightedHomogeneous_aeval {M σ τ : Type*} [AddCommMonoid M] {ω : σ → M} {ω' : τ → M}
    (f : σ → MvPolynomial τ ℝ) (hf : ∀ j, IsWeightedHomogeneous ω' (f j) (ω j))
    {φ : MvPolynomial σ ℝ} {c : M} (hφ : IsWeightedHomogeneous ω φ c) :
    IsWeightedHomogeneous ω' (aeval f φ) c := by
  rw [aeval_def, eval₂_eq]
  refine IsWeightedHomogeneous.sum _ _ _ fun s hs => ?_
  have h1 := hφ (mem_support_iff.1 hs)
  have h2 : IsWeightedHomogeneous ω' (∏ i ∈ s.support, f i ^ s i) (∑ i ∈ s.support, s i • ω i) :=
    IsWeightedHomogeneous.prod _ _ _ fun i _ => (hf i).pow (s i)
  have h3 : ∑ i ∈ s.support, s i • ω i = c := by
    rw [← h1, Finsupp.weight_apply]
    rfl
  rw [h3] at h2
  exact h2.C_mul _

omit [DecidableEq ι] in
theorem isWeightedHomogeneous_subFst {M : Type*} [AddCommMonoid M] {ω : ι ⊕ ι → M}
    {Λ : Matrix ι ι ℝ} (hΛ : ∀ i j, Λ i j ≠ 0 → ω (.inl i) = ω (.inl j))
    {φ : MvPolynomial (ι ⊕ ι) ℝ} {c : M} (hφ : IsWeightedHomogeneous ω φ c) :
    IsWeightedHomogeneous ω (subFst Λ φ) c := by
  refine isWeightedHomogeneous_aeval _ (fun j => ?_) hφ
  rcases j with j | j
  · refine IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_
    by_cases h : Λ i j = 0
    · rw [h, C_0, zero_mul]
      exact isWeightedHomogeneous_zero _ _ _
    · rw [← hΛ i j h]
      exact (isWeightedHomogeneous_X ℝ ω _).C_mul _
  · exact isWeightedHomogeneous_X ℝ ω _

omit [DecidableEq ι] in
theorem isWeightedHomogeneous_subSnd {M : Type*} [AddCommMonoid M] {ω : ι ⊕ ι → M}
    {Λ : Matrix ι ι ℝ} (hΛ : ∀ i j, Λ i j ≠ 0 → ω (.inr i) = ω (.inr j))
    {φ : MvPolynomial (ι ⊕ ι) ℝ} {c : M} (hφ : IsWeightedHomogeneous ω φ c) :
    IsWeightedHomogeneous ω (subSnd Λ φ) c := by
  refine isWeightedHomogeneous_aeval _ (fun j => ?_) hφ
  rcases j with j | j
  · exact isWeightedHomogeneous_X ℝ ω _
  · refine IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_
    by_cases h : Λ j i = 0
    · rw [h, C_0, zero_mul]
      exact isWeightedHomogeneous_zero _ _ _
    · rw [hΛ j i h]
      exact (isWeightedHomogeneous_X ℝ ω _).C_mul _

/-- Dilations act on weighted homogeneous polynomials by a factor. -/
theorem eval_dilate {σ : Type*} [Fintype σ] {ω : σ → ℝ} {χ : MvPolynomial σ ℝ} {c : ℝ}
    (hχ : IsWeightedHomogeneous ω χ c) (t : ℝ) (x : σ → ℝ) :
    eval (fun j => Real.exp (t * ω j) * x j) χ = Real.exp (t * c) * eval x χ := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have h1 : ∑ j, (s j : ℝ) * ω j = c := by
    have h2 := hχ (mem_support_iff.1 hs)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h2
    simpa using h2
  simp only [mul_pow, Finset.prod_mul_distrib]
  have h3 : ∏ j, Real.exp (t * ω j) ^ s j = Real.exp (t * c) := by
    rw [← h1, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Real.exp_natCast_mul]
    ring_nf
  rw [h3]
  ring

section Growth

theorem pow_mulVec_mem_unitSeq {U : Matrix ι ι ℝ}
    (hU : ∀ z : ℂ, (U.charpoly.map (algebraMap ℝ ℂ)).IsRoot z → ‖z‖ = 1) (v : ι → ℝ) (i : ι) :
    (fun k : ℕ => (((U ^ k).mulVec v i : ℝ) : ℂ)) ∈ UnitSeq := by
  refine mem_unitSeq_of_recurrence (U.map (algebraMap ℝ ℂ)) (fun z hz => hU z ?_)
    (fun k i => (((U ^ k).mulVec v i : ℝ) : ℂ)) (fun _ _ => 0) (fun _ => UnitSeq.zero_mem)
    (fun k => ?_) i
  · rw [← Matrix.charpoly_map]
    exact Polynomial.isRoot_of_mem_roots hz
  · funext i
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    simp [Matrix.mulVec, dotProduct]

theorem eval_mem_unitSeq {σ : Type*} (χ : MvPolynomial σ ℝ) (x : ℕ → σ → ℝ)
    (hx : ∀ j, (fun k => ((x k j : ℝ) : ℂ)) ∈ UnitSeq) :
    (fun k => ((eval (x k) χ : ℝ) : ℂ)) ∈ UnitSeq := by
  induction χ using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C]
    exact UnitSeq.algebraMap_mem (a : ℂ)
  | add p q hp hq =>
    simp only [map_add, Complex.ofReal_add]
    exact UnitSeq.add_mem hp hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X, Complex.ofReal_mul]
    exact UnitSeq.mul_mem hp (hx i)

theorem det_ne_zero_of_unit {U : Matrix ι ι ℝ}
    (hU : ∀ z : ℂ, (U.charpoly.map (algebraMap ℝ ℂ)).IsRoot z → ‖z‖ = 1) : IsUnit U.det := by
  rw [isUnit_iff_ne_zero]
  intro h
  obtain ⟨v, hv, h1⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  have h2 := hU 0 ((isRoot_map_charpoly_iff U 0).2 ⟨fun i => (v i : ℂ), fun h3 => hv ?_, ?_⟩)
  · simp at h2
  · funext i
    exact Complex.ofReal_eq_zero.1 (congrFun h3 i)
  · funext i
    have h4 := congrFun h1 i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h4
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, zero_smul,
      Pi.zero_apply]
    exact_mod_cast h4

theorem unit_inv {U : Matrix ι ι ℝ}
    (hU : ∀ z : ℂ, (U.charpoly.map (algebraMap ℝ ℂ)).IsRoot z → ‖z‖ = 1) (z : ℂ)
    (hz : (U⁻¹.charpoly.map (algebraMap ℝ ℂ)).IsRoot z) : ‖z‖ = 1 := by
  have hdet := det_ne_zero_of_unit hU
  obtain ⟨v, hv, h1⟩ := (isRoot_map_charpoly_iff _ z).1 hz
  have h2 : U.map (algebraMap ℝ ℂ) * U⁻¹.map (algebraMap ℝ ℂ) = 1 := by
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ hdet]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have h3 : v = z • (U.map (algebraMap ℝ ℂ)).mulVec v := by
    rw [← Matrix.mulVec_smul, ← h1, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_smul] at h3
    exact hv h3
  have h4 := hU z⁻¹ ((isRoot_map_charpoly_iff U _).2 ⟨v, hv, by
    rw [eq_inv_smul_iff₀ hz0]
    exact h3.symm⟩)
  rwa [norm_inv, inv_eq_one] at h4

theorem unit_transpose {U : Matrix ι ι ℝ}
    (hU : ∀ z : ℂ, (U.charpoly.map (algebraMap ℝ ℂ)).IsRoot z → ‖z‖ = 1) (z : ℂ)
    (hz : (U.transpose.charpoly.map (algebraMap ℝ ℂ)).IsRoot z) : ‖z‖ = 1 := by
  rw [Matrix.charpoly_transpose] at hz
  exact hU z hz

omit [DecidableEq ι] in
/-- A block matrix commutes with functions of the weights. -/
theorem mulVec_scale {w : ι → ℝ} {V : Matrix ι ι ℝ} (hV : ∀ i j, V i j ≠ 0 → w i = w j) (t : ℝ → ℝ)
    (x : ι → ℝ) : V.mulVec (fun j => t (w j) * x j) = fun i => t (w i) * V.mulVec x i := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : V i j = 0
  · simp [h]
  · rw [hV i j h]
    ring

theorem pow_mulVec_scale {w : ι → ℝ} {V : Matrix ι ι ℝ} (hV : ∀ i j, V i j ≠ 0 → w i = w j)
    (t : ℝ → ℝ) (x : ι → ℝ) (k : ℕ) :
    (V ^ k).mulVec (fun j => t (w j) * x j) = fun i => t (w i) * (V ^ k).mulVec x i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, mulVec_scale hV, ← Matrix.mulVec_mulVec]

/-- The powers of a block matrix with the rates removed. -/
theorem pow_mulVec_rate {w : ι → ℝ} {V M : Matrix ι ι ℝ} (hV : ∀ i j, V i j ≠ 0 → w i = w j)
    (hM : ∀ i j, M i j = Real.exp (-w i) * V i j) (x : ι → ℝ) (k : ℕ) :
    (M ^ k).mulVec x = fun i => Real.exp (-(k * w i)) * (V ^ k).mulVec x i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : ∀ y : ι → ℝ, M.mulVec y = fun i => Real.exp (-w i) * V.mulVec y i := by
      intro y
      funext i
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, hM, mul_assoc]
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, h1,
      mulVec_scale hV (fun s => Real.exp (-(k * s))), pow_succ', ← Matrix.mulVec_mulVec]
    funext i
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring

/-- The inverse iteration of a block matrix. -/
theorem pow_mulVec_inv {w : ι → ℝ} {V M : Matrix ι ι ℝ} (hV : ∀ i j, V i j ≠ 0 → w i = w j)
    (hM : ∀ i j, M i j = Real.exp (-w i) * V i j) (hdet : IsUnit V.det) (x : ι → ℝ) (k : ℕ) :
    (M ^ k).mulVec (fun i => Real.exp (k * w i) * (V⁻¹ ^ k).mulVec x i) = x := by
  rw [pow_mulVec_rate hV hM, pow_mulVec_scale hV (fun s => Real.exp (k * s)), Matrix.mulVec_mulVec]
  have h1 : V ^ k * V⁻¹ ^ k = 1 := by
    have h2 : Commute V V⁻¹ := by
      rw [Commute, SemiconjBy, Matrix.mul_nonsing_inv _ hdet, Matrix.nonsing_inv_mul _ hdet]
    rw [← h2.mul_pow, Matrix.mul_nonsing_inv _ hdet, one_pow]
  rw [h1, Matrix.one_mulVec]
  funext i
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

end Growth

/-- The weights of the variables: `-w` on the first copy and `w` on the second copy. -/
def splitWeight (w : ι → ℝ) : ι ⊕ ι → ℝ := Sum.elim (fun i => -w i) w

theorem eq_zero_of_subFst_eq_subSnd {w : ι → ℝ} {Λ : Matrix ι ι ℝ}
    (hΛ : ∀ i j, Λ i j ≠ 0 → w i = w j)
    (hunit : ∀ z : ℂ, ((Matrix.of fun i j => Real.exp (w j) * Λ i j).charpoly.map
      (algebraMap ℝ ℂ)).IsRoot z → ‖z‖ = 1) {c : ℝ} (hc : c ≠ 0) {χ : MvPolynomial (ι ⊕ ι) ℝ}
    (hχ : IsWeightedHomogeneous (splitWeight w) χ c) (h : subFst Λ χ = subSnd Λ χ) : χ = 0 := by
  set U : Matrix ι ι ℝ := Matrix.of fun i j => Real.exp (w j) * Λ i j with hUdef
  have hU0 : ∀ i j, U i j ≠ 0 → w i = w j := fun i j hij => hΛ i j (right_ne_zero_of_mul hij)
  have hUΛ : ∀ i j, Λ i j = Real.exp (-w i) * U i j := by
    intro i j
    by_cases h0 : Λ i j = 0
    · simp [U, h0]
    · simp only [U, Matrix.of_apply]
      rw [hΛ i j h0, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hUt0 : ∀ i j, U.transpose i j ≠ 0 → w i = w j := fun i j hij => (hU0 j i hij).symm
  have hUtΛ : ∀ i j, Λ.transpose i j = Real.exp (-w i) * U.transpose i j := by
    intro i j
    by_cases h0 : Λ j i = 0
    · simp [U, h0]
    · simp only [U, Matrix.of_apply, Matrix.transpose_apply]
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hdet := det_ne_zero_of_unit hunit
  have hdet' : IsUnit U.transpose.det := by rwa [Matrix.det_transpose]
  have h1 : ∀ (k : ℕ) (a b : ι → ℝ), eval (Sum.elim ((Λ.transpose ^ k).mulVec a) b) χ =
      eval (Sum.elim a ((Λ ^ k).mulVec b)) χ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro a b
      rw [pow_succ', ← Matrix.mulVec_mulVec, ← eval_subFst, h, eval_subSnd, ih, pow_succ,
        ← Matrix.mulVec_mulVec]
  -- the value is a unit sequence times a decaying exponential
  have key : ∀ (a b : ι → ℝ), ∃ s ∈ UnitSeq, ∀ k : ℕ,
      ((eval (Sum.elim a b) χ : ℝ) : ℂ) = (Real.exp (-(|c| * k)) : ℂ) * s k := by
    intro a b
    rcases lt_or_gt_of_ne hc with hc' | hc'
    · refine ⟨fun k => ((eval (Sum.elim ((U.transpose ^ k).mulVec a) ((U⁻¹ ^ k).mulVec b)) χ : ℝ) :
        ℂ), eval_mem_unitSeq χ _ ?_, fun k => ?_⟩
      · rintro (j | j)
        · exact pow_mulVec_mem_unitSeq (unit_transpose hunit) a j
        · exact pow_mulVec_mem_unitSeq (unit_inv hunit) b j
      · rw [← Complex.ofReal_mul, abs_of_neg hc']
        congr 1
        have h2 := h1 k a (fun i => Real.exp (k * w i) * (U⁻¹ ^ k).mulVec b i)
        rw [pow_mulVec_inv hU0 hUΛ hdet, pow_mulVec_rate hUt0 hUtΛ] at h2
        rw [← h2, show -(-c * (k : ℝ)) = (k : ℝ) * c by ring, ← eval_dilate hχ]
        congr 2
        funext j
        rcases j with j | j <;> simp [splitWeight]
    · refine ⟨fun k => ((eval (Sum.elim ((U.transpose⁻¹ ^ k).mulVec a) ((U ^ k).mulVec b)) χ : ℝ) :
        ℂ), eval_mem_unitSeq χ _ ?_, fun k => ?_⟩
      · rintro (j | j)
        · exact pow_mulVec_mem_unitSeq (unit_inv (unit_transpose hunit)) a j
        · exact pow_mulVec_mem_unitSeq hunit b j
      · rw [← Complex.ofReal_mul, abs_of_pos hc']
        congr 1
        have h2 := h1 k (fun i => Real.exp (k * w i) * (U.transpose⁻¹ ^ k).mulVec a i) b
        rw [pow_mulVec_inv hUt0 hUtΛ hdet', pow_mulVec_rate hU0 hUΛ] at h2
        rw [h2, show -(c * (k : ℝ)) = (-(k : ℝ)) * c by ring, ← eval_dilate hχ]
        congr 2
        funext j
        rcases j with j | j <;> simp [splitWeight]
  refine MvPolynomial.funext fun x => ?_
  obtain ⟨s, hs, h2⟩ := key (fun i => x (.inl i)) (fun i => x (.inr i))
  have h3 := tendsto_exp_mul_unitSeq hs (abs_pos.2 hc)
  simp_rw [← h2] at h3
  have h4 := tendsto_nhds_unique h3 tendsto_const_nhds
  have h5 : Sum.elim (fun i => x (.inl i)) (fun i => x (.inr i)) = x := by
    funext j
    rcases j with j | j <;> rfl
  rw [h5] at h4
  rw [map_zero]
  exact_mod_cast h4.symm

/-- Solution of the linearized conjugacy equation for one weight. -/
theorem exists_subFst_sub_subSnd {w : ι → ℝ} {Λ : Matrix ι ι ℝ}
    (hΛ : ∀ i j, Λ i j ≠ 0 → w i = w j)
    (hunit : ∀ z : ℂ, ((Matrix.of fun i j => Real.exp (w j) * Λ i j).charpoly.map
      (algebraMap ℝ ℂ)).IsRoot z → ‖z‖ = 1) {c : ℝ} (hc : c ≠ 0) {n : ℕ}
    {H : MvPolynomial (ι ⊕ ι) ℝ} (hH : H.IsHomogeneous n)
    (hHc : IsWeightedHomogeneous (splitWeight w) H c) :
    ∃ χ : MvPolynomial (ι ⊕ ι) ℝ, χ.IsHomogeneous n ∧ subFst Λ χ - subSnd Λ χ = H := by
  let W : Submodule ℝ (MvPolynomial (ι ⊕ ι) ℝ) :=
    weightedHomogeneousSubmodule ℝ (splitWeight w) c ⊓ homogeneousSubmodule (ι ⊕ ι) ℝ n
  have h1 : FiniteDimensional ℝ (homogeneousSubmodule (ι ⊕ ι) ℝ n) :=
    Module.Finite.iff_fg.2 (homogeneousSubmodule_fg _ _ n)
  have h2 : FiniteDimensional ℝ W := Submodule.finiteDimensional_of_le inf_le_right
  let L : MvPolynomial (ι ⊕ ι) ℝ →ₗ[ℝ] MvPolynomial (ι ⊕ ι) ℝ :=
    (subFst Λ).toLinearMap - (subSnd Λ).toLinearMap
  have hL : ∀ χ, L χ = subFst Λ χ - subSnd Λ χ := fun _ => rfl
  have hLW : ∀ χ ∈ W, L χ ∈ W := by
    rintro χ ⟨h3, h4⟩
    refine ⟨?_, ?_⟩
    · exact Submodule.sub_mem _
        (isWeightedHomogeneous_subFst (fun i j h => by simp [splitWeight, hΛ i j h]) h3)
        (isWeightedHomogeneous_subSnd (fun i j h => by simp [splitWeight, hΛ i j h]) h3)
    · exact Submodule.sub_mem _
        (isWeightedHomogeneous_subFst (ω := 1) (fun i j h => rfl) h4)
        (isWeightedHomogeneous_subSnd (ω := 1) (fun i j h => rfl) h4)
  have hinj : Function.Injective (L.restrict hLW) := by
    refine (injective_iff_map_eq_zero _).2 fun χ hχ => Subtype.ext ?_
    refine eq_zero_of_subFst_eq_subSnd hΛ hunit hc χ.2.1 ?_
    have h3 := congrArg Subtype.val hχ
    exact sub_eq_zero.1 h3
  obtain ⟨χ, hχ⟩ := (LinearMap.injective_iff_surjective.1 hinj) ⟨H, hHc, hH⟩
  exact ⟨χ, χ.2.2, congrArg Subtype.val hχ⟩

/-- **The linearized conjugacy equation.** Each homogeneous polynomial becomes balanced after
adding `φ (Λᵀ σ, u) - φ (σ, Λ u)`. -/
theorem exists_cohomological {w : ι → ℝ} {Λ : Matrix ι ι ℝ}
    (hΛ : ∀ i j, Λ i j ≠ 0 → w i = w j)
    (hunit : ∀ z : ℂ, ((Matrix.of fun i j => Real.exp (w j) * Λ i j).charpoly.map
      (algebraMap ℝ ℂ)).IsRoot z → ‖z‖ = 1) {n : ℕ}
    (H : MvPolynomial (ι ⊕ ι) ℝ) (hH : H.IsHomogeneous n) :
    ∃ φ g : MvPolynomial (ι ⊕ ι) ℝ, φ.IsHomogeneous n ∧ g.IsHomogeneous n ∧
      IsWeightedHomogeneous (splitWeight w) g 0 ∧ H + subFst Λ φ - subSnd Λ φ = g := by
  have h1 : ∀ s : ι ⊕ ι →₀ ℕ, ∃ φ g : MvPolynomial (ι ⊕ ι) ℝ, s ∈ H.support →
      φ.IsHomogeneous n ∧ g.IsHomogeneous n ∧ IsWeightedHomogeneous (splitWeight w) g 0 ∧
        monomial s (H.coeff s) + subFst Λ φ - subSnd Λ φ = g := by
    intro s
    by_cases hs : s ∈ H.support
    swap
    · exact ⟨0, 0, fun h => absurd h hs⟩
    have h2 : (monomial s (H.coeff s)).IsHomogeneous n := by
      refine isHomogeneous_monomial _ ?_
      by_contra h
      exact mem_support_iff.1 hs (hH.coeff_eq_zero h)
    have h3 := isWeightedHomogeneous_monomial (splitWeight w) s (H.coeff s) rfl
    by_cases h4 : Finsupp.weight (splitWeight w) s = 0
    · rw [h4] at h3
      exact ⟨0, _, fun _ => ⟨isHomogeneous_zero _ _ _, h2, h3, by simp⟩⟩
    · obtain ⟨χ, hχ, h5⟩ := exists_subFst_sub_subSnd hΛ hunit h4 h2 h3
      refine ⟨-χ, 0, fun _ => ⟨hχ.neg, isHomogeneous_zero _ _ _,
        isWeightedHomogeneous_zero _ _ _, ?_⟩⟩
      rw [← h5, map_neg, map_neg]
      ring
  choose φ g h2 using h1
  refine ⟨∑ s ∈ H.support, φ s, ∑ s ∈ H.support, g s,
    IsHomogeneous.sum _ _ _ fun s hs => (h2 s hs).1,
    IsHomogeneous.sum _ _ _ fun s hs => (h2 s hs).2.1,
    IsWeightedHomogeneous.sum _ _ _ fun s hs => (h2 s hs).2.2.1, ?_⟩
  rw [map_sum, map_sum]
  nth_rewrite 1 [H.as_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s hs => (h2 s hs).2.2.2

end ContactRigidity
