-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Local.Model
public import ContactRigidity.Local.JetAction
public import ContactRigidity.Local.RealUnitSeq

/-!
# The return map after removal of its linear part

After `j` returns the coordinates are multiplied by the `j`-th power of the linear part. In the new
coordinates the generating function of the `j`-th return has no quadratic part, and its coefficients
are exponential polynomials in `j` with unit frequencies.
-/

@[expose] public section

open MvPolynomial
open scoped NNReal

namespace ContactRigidity

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### Matrices that respect the weights -/

/-- The matrix has entries only between indices of the same weight. -/
def RespW (w : ι → ℝ≥0) (M : Matrix ι ι ℝ) : Prop := ∀ i j, M i j ≠ 0 → w i = w j

theorem respW_iff_commute (w : ι → ℝ≥0) (M : Matrix ι ι ℝ) :
    RespW w M ↔ Commute M (Matrix.diagonal fun i => (w i : ℝ)) := by
  rw [commute_iff_eq, ← Matrix.ext_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm (M i j)]
  constructor
  · intro h
    by_cases h0 : M i j = 0
    · simp [h0]
    · rw [h h0]
  · intro h h0
    exact (NNReal.coe_injective (mul_right_cancel₀ h0 h)).symm

theorem RespW.pow {w : ι → ℝ≥0} {M : Matrix ι ι ℝ} (h : RespW w M) (k : ℕ) : RespW w (M ^ k) :=
  (respW_iff_commute _ _).2 (((respW_iff_commute _ _).1 h).pow_left k)

omit [Fintype ι] [DecidableEq ι] in
theorem RespW.transpose {w : ι → ℝ≥0} {M : Matrix ι ι ℝ} (h : RespW w M) :
    RespW w M.transpose := fun i j h0 => (h j i h0).symm

theorem RespW.inv {w : ι → ℝ≥0} {M : Matrix ι ι ℝ} (h : RespW w M) (hM : IsUnit M.det) :
    RespW w M⁻¹ := by
  rw [respW_iff_commute] at h ⊢
  set D := Matrix.diagonal fun i => (w i : ℝ)
  have h1 : M⁻¹ * (M * D) * M⁻¹ = M⁻¹ * (D * M) * M⁻¹ := by rw [h.eq]
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hM, Matrix.one_mul, Matrix.mul_assoc,
    Matrix.mul_assoc D, Matrix.mul_nonsing_inv _ hM, Matrix.mul_one] at h1
  exact h1.symm

/-- The scaling `x_i ↦ exp (a w_i) x_i`. -/
noncomputable def scal (w : ι → ℝ≥0) (a : ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal fun i => Real.exp (a * w i)

omit [Fintype ι] in
theorem scal_apply (w : ι → ℝ≥0) (a : ℝ) (i : ι) : scal w a i i = Real.exp (a * w i) :=
  Matrix.diagonal_apply_eq _ _

theorem scal_mulVec (w : ι → ℝ≥0) (a : ℝ) (x : ι → ℝ) (i : ι) :
    (scal w a).mulVec x i = Real.exp (a * w i) * x i := Matrix.mulVec_diagonal _ _ _

theorem scal_mul_scal (w : ι → ℝ≥0) (a b : ℝ) : scal w a * scal w b = scal w (a + b) := by
  rw [scal, scal, Matrix.diagonal_mul_diagonal, scal]
  congr 1; funext i; rw [← Real.exp_add, add_mul]

omit [Fintype ι] in
theorem scal_zero (w : ι → ℝ≥0) : scal w 0 = 1 := by
  simp [scal]

theorem scal_pow (w : ι → ℝ≥0) (a : ℝ) (k : ℕ) : scal w a ^ k = scal w (k * a) := by
  induction k with
  | zero => simp [scal_zero]
  | succ k ih => rw [pow_succ, ih, scal_mul_scal]; congr 1; push_cast; ring

omit [Fintype ι] in
theorem scal_transpose (w : ι → ℝ≥0) (a : ℝ) : (scal w a).transpose = scal w a :=
  Matrix.diagonal_transpose _

theorem RespW.commute_scal {w : ι → ℝ≥0} {M : Matrix ι ι ℝ} (h : RespW w M) (a : ℝ) :
    Commute M (scal w a) := by
  rw [commute_iff_eq, ← Matrix.ext_iff]
  intro i j
  rw [scal, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm (M i j)]
  by_cases h0 : M i j = 0
  · simp [h0]
  · rw [h i j h0]

namespace LocalModel

variable (P : LocalModel ι)

/-- The linear part without the rates. -/
noncomputable def U : Matrix ι ι ℝ := Matrix.of fun i j => Real.exp (P.w j) * P.Lam i j

theorem unitSpec_U : UnitSpec P.U := P.Lam_unit

theorem respW_U : RespW P.w P.U := fun i j h => P.Lam_weight i j (right_ne_zero_of_mul h)

theorem isUnit_det_U : IsUnit P.U.det := P.unitSpec_U.isUnit_det

theorem Lam_eq : P.Lam = P.U * scal P.w (-1) := by
  ext i j
  rw [scal, Matrix.mul_diagonal, U, Matrix.of_apply, mul_right_comm, ← Real.exp_add]
  simp

theorem Lam_pow (k : ℕ) : P.Lam ^ k = P.U ^ k * scal P.w (-k) := by
  rw [P.Lam_eq, (P.respW_U.commute_scal _).mul_pow, scal_pow]; simp

theorem Lam_pow' (k : ℕ) : P.Lam ^ k = scal P.w (-k) * P.U ^ k := by
  rw [P.Lam_pow, ((P.respW_U.pow k).commute_scal _).eq]

theorem isUnit_det_Lam : IsUnit P.Lam.det := by
  rw [P.Lam_eq, Matrix.det_mul]
  refine P.isUnit_det_U.mul ?_
  rw [scal, Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.2 fun i _ => (Real.exp_pos _).ne'

theorem Lam_inv_pow (k : ℕ) : P.Lam⁻¹ ^ k = scal P.w k * P.U⁻¹ ^ k := by
  have h1 : P.Lam ^ k * P.Lam⁻¹ ^ k = 1 := by
    rw [Matrix.inv_pow', Matrix.mul_nonsing_inv]
    rw [Matrix.det_pow]; exact P.isUnit_det_Lam.pow k
  have h2 : (scal P.w k * P.U⁻¹ ^ k) * P.Lam ^ k = 1 := by
    rw [P.Lam_pow, Matrix.mul_assoc, ← Matrix.mul_assoc _ (P.U ^ k), Matrix.inv_pow',
      Matrix.nonsing_inv_mul, Matrix.one_mul, scal_mul_scal]
    · simp [scal_zero]
    · rw [Matrix.det_pow]; exact P.isUnit_det_U.pow k
  calc P.Lam⁻¹ ^ k = ((scal P.w k * P.U⁻¹ ^ k) * P.Lam ^ k) * P.Lam⁻¹ ^ k := by
        rw [h2, Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]

/-! ### The generating function in the new coordinates -/

/-- The linear substitution in both copies of the variables. -/
noncomputable def linS : ι ⊕ ι → MvPolynomial (ι ⊕ ι) RSeq :=
  Sum.elim (fun i => ∑ l, C (powS P.unitSpec_U.transpose i l) * X (.inl l))
    (fun i => ∑ l, C (algebraMap ℝ RSeq (Real.exp (P.w i)) *
      shiftS (powS P.unitSpec_U.inv i l)) * X (.inr l))

/-- The generating function of the `j`-th return as a polynomial over the ring of sequences. -/
noncomputable def HS : MvPolynomial (ι ⊕ ι) RSeq := aeval P.linS P.h

/-- The linear substitution at time `j`. -/
noncomputable def linM (j : ℕ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks (P.Lam.transpose ^ j) 0 0 (P.Lam⁻¹ ^ (j + 1))

/-- Scaling the two copies in opposite directions does not change `h`. -/
theorem eval_scal_h (a : ℝ) (s u : ι → ℝ) :
    eval (Sum.elim ((scal P.w (-a)).mulVec s) ((scal P.w a).mulVec u)) P.h =
      eval (Sum.elim s u) P.h := by
  rw [eval_eq', eval_eq']
  refine Finset.sum_congr rfl fun d hd => ?_
  congr 1
  have hb := P.h_balanced d (MvPolynomial.mem_support_iff.1 hd)
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, scal_mulVec, mul_pow, Finset.prod_mul_distrib]
  have h1 : (∏ i, Real.exp (-a * P.w i) ^ d (.inl i)) * ∏ i, Real.exp (a * P.w i) ^ d (.inr i)
      = 1 := by
    simp only [← Real.exp_natCast_mul, ← Real.exp_sum, ← Real.exp_add]
    rw [Real.exp_eq_one_iff]
    have hb' : ∑ i, (d (.inl i) : ℝ) * P.w i = ∑ i, (d (.inr i) : ℝ) * P.w i := by
      exact_mod_cast congrArg ((↑) : ℝ≥0 → ℝ) hb
    have h2 : ∀ (e : ℝ) (n : ι → ℕ), ∑ i, (n i : ℝ) * (e * P.w i) =
        e * ∑ i, (n i : ℝ) * P.w i := by
      intro e n; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [h2, h2, hb']; ring
  calc _ = ((∏ i, Real.exp (-a * P.w i) ^ d (.inl i)) * ∏ i, Real.exp (a * P.w i) ^ d (.inr i)) *
        ((∏ i, s i ^ d (.inl i)) * ∏ i, u i ^ d (.inr i)) := by ring
    _ = _ := by rw [h1, one_mul]

theorem eval_aeval_linear {τ : Type*} [Fintype τ] (N : Matrix τ τ ℝ) (x : τ → ℝ)
    (p : MvPolynomial τ ℝ) :
    eval x (aeval (fun a => ∑ b, C (N a b) * X b) p) = eval (N.mulVec x) p := by
  induction p using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, hp, map_sum, eval_C, eval_X]
    rfl

theorem eval_map_aeval {τ τ' : Type*} (g : τ → MvPolynomial τ' RSeq) (j : ℕ) (x : τ' → ℝ)
    (p : MvPolynomial τ ℝ) :
    eval x (map (evS j) (aeval g p)) = eval (fun a => eval x (map (evS j) (g a))) p := by
  induction p using MvPolynomial.induction_on with
  | C z =>
    rw [aeval_C, eval_C, MvPolynomial.algebraMap_apply, map_C, eval_C]; rfl
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, hp, eval_X]

theorem map_HS (j : ℕ) : map (evS j) P.HS = aeval (fun a => ∑ b, C (P.linM j a b) * X b) P.h := by
  refine MvPolynomial.funext fun x => ?_
  rw [eval_aeval_linear, HS, eval_map_aeval]
  have h1 : (P.linM j).mulVec x = Sum.elim
      ((scal P.w (-j)).mulVec ((P.U.transpose ^ j).mulVec (x ∘ Sum.inl)))
      ((scal P.w j).mulVec ((scal P.w 1).mulVec ((P.U⁻¹ ^ (j + 1)).mulVec (x ∘ Sum.inr)))) := by
    have hx : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := (Sum.elim_comp_inl_inr x).symm
    conv_lhs => rw [hx]
    rw [linM, Matrix.fromBlocks_mulVec]
    simp only [Matrix.zero_mulVec, add_zero, zero_add, Matrix.mulVec_mulVec]
    have e1 : P.Lam.transpose ^ j = scal P.w (-j) * P.U.transpose ^ j := by
      rw [← Matrix.transpose_pow, P.Lam_pow, Matrix.transpose_mul, scal_transpose,
        Matrix.transpose_pow]
    have e2 : P.Lam⁻¹ ^ (j + 1) = scal P.w j * (scal P.w 1 * P.U⁻¹ ^ (j + 1)) := by
      rw [P.Lam_inv_pow, ← Matrix.mul_assoc, scal_mul_scal]; push_cast; rfl
    rw [e1, e2]
    simp
  rw [h1, P.eval_scal_h]
  congr 2
  funext a
  rcases a with i | i
  · simp only [linS, Sum.elim_inl, map_sum, map_mul, map_C, map_X, eval_C, eval_X, evS_powS]
    rfl
  · simp only [linS, Sum.elim_inr, map_sum, map_mul, map_C, map_X, eval_C, eval_X, evS_shiftS,
      evS_powS, evS_algebraMap, scal_mulVec, one_mul, mul_assoc]
    rw [← Finset.mul_sum]
    rfl

theorem eval_map_HS (j : ℕ) (σ x : ι → ℝ) :
    eval (Sum.elim σ x) (map (evS j) P.HS) =
      eval (Sum.elim ((P.Lam.transpose ^ j).mulVec σ) ((P.Lam⁻¹ ^ (j + 1)).mulVec x)) P.h := by
  rw [P.map_HS, eval_aeval_linear, linM, Matrix.fromBlocks_mulVec]
  simp

theorem eval_pderiv_inl_HS (j : ℕ) (σ x : ι → ℝ) (i : ι) :
    eval (Sum.elim σ x) (map (evS j) (pderiv (.inl i) P.HS)) =
      (P.Lam ^ j).mulVec (fun l => eval (Sum.elim ((P.Lam.transpose ^ j).mulVec σ)
        ((P.Lam⁻¹ ^ (j + 1)).mulVec x)) (pderiv (.inl l) P.h)) i := by
  rw [← pderiv_map, P.map_HS, pderiv_aeval_linear (fun a b => P.linM j a b), map_sum,
    Fintype.sum_sum_type]
  simp only [map_mul, eval_C, eval_aeval_linear, linM, Matrix.fromBlocks_mulVec,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add, Matrix.zero_mulVec, Sum.elim_comp_inl,
    Sum.elim_comp_inr, ← Matrix.transpose_pow, Matrix.transpose_apply]
  rfl

theorem eval_pderiv_inr_HS (j : ℕ) (σ x : ι → ℝ) (i : ι) :
    (P.Lam.transpose ^ (j + 1)).mulVec
      (fun l => eval (Sum.elim σ x) (map (evS j) (pderiv (.inr l) P.HS))) i =
      eval (Sum.elim ((P.Lam.transpose ^ j).mulVec σ)
        ((P.Lam⁻¹ ^ (j + 1)).mulVec x)) (pderiv (.inr i) P.h) := by
  have h1 : (fun l => eval (Sum.elim σ x) (map (evS j) (pderiv (.inr l) P.HS))) =
      (P.Lam⁻¹ ^ (j + 1)).transpose.mulVec (fun l => eval (Sum.elim
        ((P.Lam.transpose ^ j).mulVec σ) ((P.Lam⁻¹ ^ (j + 1)).mulVec x))
            (pderiv (.inr l) P.h)) := by
    funext l
    rw [← pderiv_map, P.map_HS, pderiv_aeval_linear (fun a b => P.linM j a b), map_sum,
    Fintype.sum_sum_type]
    simp only [map_mul, eval_C, eval_aeval_linear, linM, Matrix.fromBlocks_mulVec,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, Matrix.zero_mulVec, Sum.elim_comp_inl,
      Sum.elim_comp_inr]
    rfl
  rw [h1, Matrix.mulVec_mulVec, ← Matrix.transpose_pow, ← Matrix.transpose_mul, Matrix.inv_pow',
    Matrix.nonsing_inv_mul, Matrix.transpose_one, Matrix.one_mulVec]
  rw [Matrix.det_pow]; exact P.isUnit_det_Lam.pow _

/-! ### The monomials of the generating function -/

/-- The weight in the first copy, the weight in the second copy, and the degree. -/
noncomputable def triW : ι ⊕ ι → ℝ≥0 × ℝ≥0 × ℕ :=
  Sum.elim (fun i => (P.w i, 0, 1)) (fun i => (0, P.w i, 1))

theorem weight_triW (d : (ι ⊕ ι) →₀ ℕ) : Finsupp.weight P.triW d =
    (∑ i, (d (.inl i) : ℝ≥0) * P.w i, ∑ i, (d (.inr i) : ℝ≥0) * P.w i, ∑ a, d a) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp only [triW, Sum.elim_inl, Sum.elim_inr]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [Prod.fst_sum]
  · simp [Prod.fst_sum, Prod.snd_sum]
  · simp [Prod.snd_sum, Fintype.sum_sum_type]

theorem linS_homogeneous (a : ι ⊕ ι) : IsWeightedHomogeneous P.triW (P.linS a) (P.triW a) := by
  have hterm : ∀ (s : Finset ι) (f : ι → MvPolynomial (ι ⊕ ι) RSeq) (n : ℝ≥0 × ℝ≥0 × ℕ),
      (∀ l, IsWeightedHomogeneous P.triW (f l) n) →
      IsWeightedHomogeneous P.triW (∑ l ∈ s, f l) n := by
    intro s f n hf
    exact Submodule.sum_mem (weightedHomogeneousSubmodule RSeq P.triW n) fun l _ => hf l
  have hCX : ∀ (z : RSeq) (b : ι ⊕ ι), IsWeightedHomogeneous P.triW (C z * X b) (P.triW b) := by
    intro z b
    have := (isWeightedHomogeneous_C P.triW z).mul (isWeightedHomogeneous_X RSeq P.triW b)
    rwa [zero_add] at this
  rcases a with i | i
  · refine hterm _ _ _ fun l => ?_
    by_cases hl : P.w l = P.w i
    · have := hCX (powS P.unitSpec_U.transpose i l) (.inl l)
      rwa [show P.triW (.inl l) = P.triW (.inl i) by simp [triW, hl]] at this
    · have h0 : powS P.unitSpec_U.transpose i l = 0 := by
        refine rSeq_ext fun j => ?_
        rw [evS_powS, map_zero]
        by_contra h
        exact hl ((P.respW_U.transpose.pow j) i l h).symm
      rw [h0, map_zero, zero_mul]
      exact isWeightedHomogeneous_zero _ _ _
  · refine hterm _ _ _ fun l => ?_
    by_cases hl : P.w l = P.w i
    · have := hCX (algebraMap ℝ RSeq (Real.exp (P.w i)) *
        shiftS (powS P.unitSpec_U.inv i l)) (.inr l)
      rwa [show P.triW (.inr l) = P.triW (.inr i) by simp [triW, hl]] at this
    · have h0 : shiftS (powS P.unitSpec_U.inv i l) = 0 := by
        refine rSeq_ext fun j => ?_
        rw [evS_shiftS, evS_powS, map_zero]
        by_contra h
        exact hl (((P.respW_U.inv P.isUnit_det_U).pow (j + 1)) i l h).symm
      rw [h0, mul_zero, map_zero, zero_mul]
      exact isWeightedHomogeneous_zero _ _ _

theorem HS_monomials {ν : (ι ⊕ ι) →₀ ℕ} (hν : P.HS.coeff ν ≠ 0) :
    ∑ i, (ν (.inl i) : ℝ≥0) * P.w i = ∑ i, (ν (.inr i) : ℝ≥0) * P.w i ∧ 3 ≤ ∑ a, ν a := by
  rw [HS, aeval_def, eval₂_eq', coeff_sum] at hν
  obtain ⟨μ, hμ, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hν
  have h2 : IsWeightedHomogeneous P.triW (∏ a, P.linS a ^ μ a) (∑ a, μ a • P.triW a) :=
    IsWeightedHomogeneous.prod _ _ _ fun a _ => (P.linS_homogeneous a).pow (μ a)
  rw [MvPolynomial.algebraMap_apply, coeff_C_mul] at h1
  have h3 := h2 (right_ne_zero_of_mul h1)
  have h4 : ∑ a, μ a • P.triW a = Finsupp.weight P.triW μ := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  rw [h4, P.weight_triW, P.weight_triW] at h3
  have hμ' := MvPolynomial.mem_support_iff.1 hμ
  have e1 := congrArg Prod.fst h3
  have e2 := congrArg (fun p => p.2.1) h3
  have e3 := congrArg (fun p => p.2.2) h3
  simp only at e1 e2 e3
  exact ⟨by rw [e1, e2, P.h_balanced μ hμ'], by rw [e3]; exact P.h_degree μ hμ'⟩

omit [DecidableEq ι] in
theorem weight_lower (w : ι → ℝ≥0) {m : ℝ≥0} (hm : ∀ i, m ≤ w i) (n : ι → ℕ) :
    (m : ℝ) * ∑ i, (n i : ℝ) ≤ ∑ i, (n i : ℝ) * w i ∧
    ∀ l, n l ≠ 0 → (w l : ℝ) + m * ∑ i, (n i : ℝ) ≤ ∑ i, (n i : ℝ) * w i + m := by
  have h0 : ∀ i, 0 ≤ (n i : ℝ) * ((w i : ℝ) - m) := fun i =>
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (by exact_mod_cast hm i))
  have h1 : ∑ i, (n i : ℝ) * ((w i : ℝ) - m) = ∑ i, (n i : ℝ) * w i - m * ∑ i, (n i : ℝ) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, mul_comm (m : ℝ)]
  constructor
  · have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h0 i
    linarith
  · intro l hl
    have h2 := Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ l)
    have h3 : (1 : ℝ) ≤ n l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hl
    have h4 : (w l : ℝ) - m ≤ (n l : ℝ) * ((w l : ℝ) - m) := by
      have : (0 : ℝ) ≤ (w l : ℝ) - m := sub_nonneg.2 (by exact_mod_cast hm l)
      nlinarith
    linarith

theorem gain_HS {m : ℝ≥0} (hm0 : 0 < m) (hm : ∀ i, m ≤ P.w i) :
    Gain (fun i => P.w i + m) m P.HS := by
  have hm0' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hw : ∀ i, (m : ℝ) ≤ P.w i := fun i => by exact_mod_cast hm i
  have hr : ∀ ν : (ι ⊕ ι) →₀ ℕ, ((rWeight (fun i => P.w i + m) ν : ℝ≥0) : ℝ) =
      ∑ i, (ν (.inr i) : ℝ) * P.w i + m * ∑ i, (ν (.inr i) : ℝ) := by
    intro ν
    rw [rWeight]; push_cast
    simp only [mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, mul_comm (m : ℝ)]
  have hH : ∀ ν, P.HS.coeff ν ≠ 0 →
      ∑ i, (ν (.inl i) : ℝ) * P.w i = ∑ i, (ν (.inr i) : ℝ) * P.w i ∧
      (3 : ℝ) ≤ ∑ i, (ν (.inl i) : ℝ) + ∑ i, (ν (.inr i) : ℝ) := by
    intro ν hν
    obtain ⟨h1, h2⟩ := P.HS_monomials hν
    refine ⟨by exact_mod_cast congrArg ((↑) : ℝ≥0 → ℝ) h1, ?_⟩
    rw [Fintype.sum_sum_type] at h2
    exact_mod_cast h2
  have hinl : ∀ i ν, (pderiv (.inl i) P.HS).coeff ν ≠ 0 →
      ∑ l, (ν (.inl l) : ℝ) * P.w l + P.w i = ∑ l, (ν (.inr l) : ℝ) * P.w l ∧
      (2 : ℝ) ≤ ∑ l, (ν (.inl l) : ℝ) + ∑ l, (ν (.inr l) : ℝ) := by
    intro i ν hν
    rw [coeff_pderiv] at hν
    obtain ⟨h1, h2⟩ := hH _ (left_ne_zero_of_mul hν)
    simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_apply, Sum.inl.injEq,
        reduceCtorEq, ite_false,
      add_zero, Nat.cast_add, add_mul, Finset.sum_add_distrib, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      at h1 h2
    exact ⟨h1, by linarith⟩
  have hinr : ∀ i ν, (pderiv (.inr i) P.HS).coeff ν ≠ 0 →
      ∑ l, (ν (.inl l) : ℝ) * P.w l = ∑ l, (ν (.inr l) : ℝ) * P.w l + P.w i ∧
      (2 : ℝ) ≤ ∑ l, (ν (.inl l) : ℝ) + ∑ l, (ν (.inr l) : ℝ) := by
    intro i ν hν
    rw [coeff_pderiv] at hν
    obtain ⟨h1, h2⟩ := hH _ (left_ne_zero_of_mul hν)
    simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_apply, Sum.inr.injEq,
        reduceCtorEq, ite_false,
      add_zero, Nat.cast_add, add_mul, Finset.sum_add_distrib, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      at h1 h2
    exact ⟨h1, by linarith⟩
  -- a number of factors is zero or at least one
  have hcases : ∀ n : ι → ℕ, (∑ i, (n i : ℝ) = 0 ∧ ∑ i, (n i : ℝ) * P.w i = 0) ∨
      1 ≤ ∑ i, (n i : ℝ) := by
    intro n
    rcases Nat.eq_zero_or_pos (∑ i, n i) with h | h
    · left
      have h1 : ∀ i, n i = 0 := fun i => (Finset.sum_eq_zero_iff.1 h) i (Finset.mem_univ i)
      simp [h1]
    · right; exact_mod_cast h
  have hcases2 : ∀ n : ι → ℕ, ∑ i, (n i : ℝ) ≤ 1 ∨ 2 ≤ ∑ i, (n i : ℝ) := by
    intro n
    rcases Nat.lt_or_ge (∑ i, n i) 2 with h | h
    · left; exact_mod_cast Nat.lt_succ_iff.1 h
    · right; exact_mod_cast h
  refine ⟨hm0, fun i => le_add_of_nonneg_left (by positivity), ?_, ?_, ?_, ?_⟩
  · intro ν hν
    obtain ⟨h1, h2⟩ := hH ν hν
    rw [← NNReal.coe_le_coe, hr]
    have l1 := (weight_lower P.w hm fun i => ν (.inl i)).1
    have l2 := (weight_lower P.w hm fun i => ν (.inr i)).1
    rcases hcases fun i => ν (.inr i) with ⟨h3, h4⟩ | h3
    · rw [h4] at h1; rw [h1] at l1; nlinarith
    · nlinarith
  · intro i ν hν
    obtain ⟨h1, h2⟩ := hinl i ν hν
    rw [← NNReal.coe_le_coe, hr]
    push_cast
    have l1 := (weight_lower P.w hm fun i => ν (.inl i)).1
    have l2 := (weight_lower P.w hm fun i => ν (.inr i)).1
    have l3 := hw i
    have p1 : 0 ≤ ∑ l, (ν (.inl l) : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    rcases hcases2 fun i => ν (.inr i) with h3 | h3
    · rcases hcases fun i => ν (.inr i) with ⟨h4, h5⟩ | h4
      · nlinarith
      · nlinarith
    · nlinarith
  · intro i ν hν l hl
    obtain ⟨h1, h2⟩ := hinl i ν hν
    rw [← NNReal.coe_le_coe, hr]
    push_cast
    have l1 := (weight_lower P.w hm fun i => ν (.inl i)).2 l hl
    have l3 := hw i
    have l4 : 1 ≤ ∑ l, (ν (.inl l) : ℝ) := by
      rcases hcases fun i => ν (.inl i) with ⟨h4, _⟩ | h4
      · have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Nat.cast_nonneg _).1 h4 l
          (Finset.mem_univ l)
        exact absurd (by exact_mod_cast this) hl
      · exact h4
    rcases hcases fun i => ν (.inr i) with ⟨h4, h5⟩ | h4
    · nlinarith
    · nlinarith
  · intro i ν hν l hl
    obtain ⟨h1, h2⟩ := hinr i ν hν
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [hr]
    have l1 := (weight_lower P.w hm fun i => ν (.inl i)).2 l hl
    nlinarith

end LocalModel

end ContactRigidity
