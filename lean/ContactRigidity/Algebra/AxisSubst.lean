-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Algebra.AxisCompare

/-!
# Partial evaluation of polynomials in two copies of the variables

Coefficients of `H (p, X)` and `H (X, q)`, and the recovery of a balanced polynomial from its
partial evaluations at the points of a neighbourhood of zero.
-/

@[expose] public section

open MvPolynomial
open scoped NNReal

namespace ContactRigidity

section Eval

variable {τ : Type*} [Fintype τ]

theorem evalFst_eq_sum (H : MvPolynomial (τ ⊕ τ) ℝ) (p : τ → ℝ) :
    evalFst H p = ∑ m ∈ H.support,
      monomial (Finsupp.equivFunOnFinite.symm fun t => m (.inr t))
        (H.coeff m * ∏ t, p t ^ m (.inl t)) := by
  classical
  rw [evalFst, aeval_def, eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Fintype.prod_sum_type, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [Sum.elim_inl, Sum.elim_inr, Finsupp.equivFunOnFinite_symm_apply_apply, map_mul,
    map_prod, map_pow, algebraMap_eq]
  ring

theorem evalSnd_eq_sum (H : MvPolynomial (τ ⊕ τ) ℝ) (q : τ → ℝ) :
    evalSnd H q = ∑ m ∈ H.support,
      monomial (Finsupp.equivFunOnFinite.symm fun t => m (.inl t))
        (H.coeff m * ∏ t, q t ^ m (.inr t)) := by
  classical
  rw [evalSnd, aeval_def, eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Fintype.prod_sum_type, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [Sum.elim_inl, Sum.elim_inr, Finsupp.equivFunOnFinite_symm_apply_apply, map_mul,
    map_prod, map_pow, algebraMap_eq]
  ring

theorem exists_of_coeff_evalFst {H : MvPolynomial (τ ⊕ τ) ℝ} {p : τ → ℝ} {n : τ →₀ ℕ}
    (h : (evalFst H p).coeff n ≠ 0) : ∃ m, H.coeff m ≠ 0 ∧ ∀ t, m (.inr t) = n t := by
  classical
  rw [evalFst_eq_sum, coeff_sum] at h
  obtain ⟨m, hm, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [coeff_monomial] at hne
  refine ⟨m, MvPolynomial.mem_support_iff.1 hm, fun t => ?_⟩
  by_cases hn : n = Finsupp.equivFunOnFinite.symm fun t => m (.inr t)
  · rw [hn]; rfl
  · exact absurd (ite_eq_right hn) hne

theorem exists_of_coeff_evalSnd {H : MvPolynomial (τ ⊕ τ) ℝ} {q : τ → ℝ} {n : τ →₀ ℕ}
    (h : (evalSnd H q).coeff n ≠ 0) : ∃ m, H.coeff m ≠ 0 ∧ ∀ t, m (.inl t) = n t := by
  classical
  rw [evalSnd_eq_sum, coeff_sum] at h
  obtain ⟨m, hm, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [coeff_monomial] at hne
  refine ⟨m, MvPolynomial.mem_support_iff.1 hm, fun t => ?_⟩
  by_cases hn : n = Finsupp.equivFunOnFinite.symm fun t => m (.inl t)
  · rw [hn]; rfl
  · exact absurd (ite_eq_right hn) hne

theorem monWeight_evalFst {ω : τ → ℝ≥0} {b : ℝ≥0} {H : MvPolynomial (τ ⊕ τ) ℝ}
    (hH : IsBalanced ω b H) {p : τ → ℝ} {n : τ →₀ ℕ} (h : (evalFst H p).coeff n ≠ 0) :
    monWeight ω n = b := by
  obtain ⟨m, hm, hmn⟩ := exists_of_coeff_evalFst h
  simpa only [monWeight, hmn] using (hH m hm).2

theorem monWeight_evalSnd {ω : τ → ℝ≥0} {b : ℝ≥0} {H : MvPolynomial (τ ⊕ τ) ℝ}
    (hH : IsBalanced ω b H) {q : τ → ℝ} {n : τ →₀ ℕ} (h : (evalSnd H q).coeff n ≠ 0) :
    monWeight ω n = b := by
  obtain ⟨m, hm, hmn⟩ := exists_of_coeff_evalSnd h
  simpa only [monWeight, hmn] using (hH m hm).1

omit [Fintype τ] in
theorem eval_evalFst (H : MvPolynomial (τ ⊕ τ) ℝ) (p q : τ → ℝ) :
    eval q (evalFst H p) = eval (Sum.elim p q) H := by
  unfold evalFst
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f x hf => rcases x with s | s <;> simp [hf]

omit [Fintype τ] in
theorem eval_evalSnd (H : MvPolynomial (τ ⊕ τ) ℝ) (p q : τ → ℝ) :
    eval p (evalSnd H q) = eval (Sum.elim p q) H := by
  unfold evalSnd
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f x hf => rcases x with s | s <;> simp [hf]

omit [Fintype τ] in
theorem evalFst_rename {σ : Type*} (j : σ → τ) (H : MvPolynomial (σ ⊕ σ) ℝ) (p : τ → ℝ) :
    evalFst (rename (Sum.map j j) H) p = rename j (evalFst H (p ∘ j)) := by
  unfold evalFst
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f x hf => rcases x with s | s <;> simp [hf]

omit [Fintype τ] in
theorem evalSnd_rename {σ : Type*} (j : σ → τ) (H : MvPolynomial (σ ⊕ σ) ℝ) (q : τ → ℝ) :
    evalSnd (rename (Sum.map j j) H) q = rename j (evalSnd H (q ∘ j)) := by
  unfold evalSnd
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f x hf => rcases x with s | s <;> simp [hf]

end Eval

section Interpolation

variable {σ : Type*} [Fintype σ]

omit [Fintype σ] in
/-- Polynomials that agree at the points of a rich family are equal. -/
theorem eq_of_eval_rich {𝔭 : Type*} {P : 𝔭 → σ → ℝ} (hP : IsRich P) {f g : MvPolynomial σ ℝ}
    (h : ∀ x, eval (P x) f = eval (P x) g) : f = g := by
  obtain ⟨ε, hε, hP⟩ := hP
  refine MvPolynomial.funext_set (fun _ => Set.Ioo (-ε) ε) (fun _ => Set.Ioo_infinite (by linarith))
    fun v hv => ?_
  obtain ⟨x, rfl⟩ := hP v fun i => abs_lt.2 (hv i (Set.mem_univ i))
  exact h x

/-- Two families of polynomials of weight `b` with `f_x (q_y) = g_y (p_x)` come from one polynomial
of weight `b` in both groups of variables. -/
theorem exists_balanced_of_eval_eq {𝔭 𝔮 : Type*} {ω : σ → ℝ≥0} (hω : ∀ s, 0 < ω s) (b : ℝ≥0)
    {P : 𝔭 → σ → ℝ} {Q : 𝔮 → σ → ℝ} (hP : IsRich P) (hQ : IsRich Q)
    (f : 𝔭 → MvPolynomial σ ℝ) (g : 𝔮 → MvPolynomial σ ℝ)
    (hf : ∀ x m, (f x).coeff m ≠ 0 → monWeight ω m = b)
    (hg : ∀ y m, (g y).coeff m ≠ 0 → monWeight ω m = b)
    (h : ∀ x y, eval (Q y) (f x) = eval (P x) (g y)) :
    ∃ H : MvPolynomial (σ ⊕ σ) ℝ, IsBalanced ω b H ∧ (∀ x, evalFst H (P x) = f x) ∧
      ∀ y, evalSnd H (Q y) = g y := by
  classical
  have hfin : {m : σ →₀ ℕ | monWeight ω m = b}.Finite :=
    (finite_monWeight_le hω b).subset fun m hm => (show monWeight ω m = b from hm).le
  let M : Finset (σ →₀ ℕ) := hfin.toFinset
  have hM : ∀ m, m ∈ M ↔ monWeight ω m = b := fun m => by simp [M]
  -- evaluation at `Q y` on the coefficient vectors
  let ev : 𝔮 → (M → ℝ) →ₗ[ℝ] ℝ := fun y =>
    ∑ m : M, (∏ s, Q y s ^ m.1 s) • LinearMap.proj m
  have hev : ∀ y φ, ev y φ = ∑ m : M, (∏ s, Q y s ^ m.1 s) * φ m := by
    intro y φ
    simp [ev, LinearMap.sum_apply]
  have hspan : ∀ m : M, ∃ co : 𝔮 →₀ ℝ, (co.sum fun y a => a • ev y) = LinearMap.proj m := by
    intro m
    apply (Finsupp.mem_span_range_iff_exists_finsupp).1
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
    intro φ hφ
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hφ ⊢
    have hz : (∑ m : M, monomial m.1 (φ m) : MvPolynomial σ ℝ) = 0 := by
      refine eq_of_eval_rich hQ fun y => ?_
      rw [map_zero, map_sum, ← hφ y, hev]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), mul_comm]
    have h1 : (∑ m : M, monomial m.1 (φ m) : MvPolynomial σ ℝ).coeff m.1 = φ m := by
      rw [coeff_sum, Finset.sum_eq_single m]
      · simp
      · intro m' _ hne
        rw [coeff_monomial, ite_eq_right]
        exact fun hcon => hne (Subtype.ext hcon.symm)
      · simp
    rw [hz] at h1
    simpa using h1.symm
  choose co hco using hspan
  have hco' : ∀ (m : M) (φ : M → ℝ),
      ∑ y ∈ (co m).support, co m y * ∑ m' : M, (∏ s, Q y s ^ m'.1 s) * φ m' = φ m := by
    intro m φ
    have := congrArg (fun L : (M → ℝ) →ₗ[ℝ] ℝ => L φ) (hco m)
    simpa [Finsupp.sum, LinearMap.sum_apply, hev] using this
  let H : MvPolynomial (σ ⊕ σ) ℝ := ∑ m : M, ∑ y ∈ (co m).support,
    C (co m y) * (rename Sum.inl (g y) * rename Sum.inr (monomial m.1 (1 : ℝ)))
  have hfst : ∀ x, evalFst H (P x) = f x := by
    intro x
    have h1 : ∀ r : MvPolynomial σ ℝ, evalFst (rename Sum.inl r) (P x) = C (eval (P x) r) := by
      intro r
      unfold evalFst
      induction r using MvPolynomial.induction_on with
      | C a => simp
      | add f g hf hg => simp only [map_add, hf, hg]
      | mul_X f x hf => simp [hf]
    have h2 : ∀ r : MvPolynomial σ ℝ, evalFst (rename Sum.inr r) (P x) = r := by
      intro r
      unfold evalFst
      rw [aeval_rename]
      exact aeval_X_left_apply r
    have h3 : evalFst H (P x) = ∑ m : M, monomial m.1 ((f x).coeff m.1) := by
      have h4 : evalFst H (P x) = ∑ m : M, ∑ y ∈ (co m).support,
          C (co m y) * (evalFst (rename Sum.inl (g y)) (P x) *
            evalFst (rename Sum.inr (monomial m.1 (1 : ℝ))) (P x)) := by
        simp only [H, evalFst, map_sum, map_mul, aeval_C, algebraMap_eq]
      rw [h4]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [h1, h2, ← h x, C_mul_monomial, mul_one]
      rw [← map_sum]
      congr 1
      rw [← hco' m fun m' => (f x).coeff m'.1]
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 1
      rw [eval_eq']
      have hsub : (f x).support ⊆ M := fun m' hm' =>
        (hM m').2 (hf x m' (MvPolynomial.mem_support_iff.1 hm'))
      rw [Finset.sum_subset hsub, ← Finset.sum_coe_sort M]
      · exact Finset.sum_congr rfl fun m' _ => mul_comm _ _
      · intro m' _ hm'
        rw [MvPolynomial.notMem_support_iff.1 hm', zero_mul]
    rw [h3, Finset.sum_coe_sort M fun m => monomial m ((f x).coeff m)]
    ext n
    rw [coeff_sum]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq]
    split_ifs with hn
    · rfl
    · by_contra hcon
      exact hn ((hM n).2 (hf x n (Ne.symm hcon)))
  refine ⟨H, ?_, hfst, ?_⟩
  · intro n hn
    rw [coeff_sum] at hn
    obtain ⟨m, _, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    rw [coeff_sum] at hn
    obtain ⟨y, _, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    rw [coeff_C_mul] at hn
    have hn := right_ne_zero_of_mul hn
    rw [coeff_mul] at hn
    obtain ⟨⟨n₁, n₂⟩, h12, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at h12
    dsimp only at h12 hn
    obtain ⟨m₁, rfl, hm₁⟩ := coeff_rename_ne_zero _ _ _ (left_ne_zero_of_mul hn)
    obtain ⟨m₂, rfl, hm₂⟩ := coeff_rename_ne_zero _ _ _ (right_ne_zero_of_mul hn)
    rw [coeff_monomial] at hm₂
    have hm₂' : m₂ = m.1 := by
      by_contra hcon
      exact hm₂ (ite_eq_right hcon)
    subst hm₂'
    rw [← h12]
    have h5 : ∀ s, (m₁.mapDomain Sum.inl + m.1.mapDomain Sum.inr : σ ⊕ σ →₀ ℕ) (.inl s) = m₁ s := by
      intro s
      rw [add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
        Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero]
    have h6 : ∀ s, (m₁.mapDomain Sum.inl + m.1.mapDomain Sum.inr : σ ⊕ σ →₀ ℕ) (.inr s) =
        m.1 s := by
      intro s
      rw [add_apply, Finsupp.mapDomain_apply_of_injective Sum.inr_injective,
        Finsupp.mapDomain_of_notMem_range _ _ (by simp), zero_add]
    simp only [h5, h6]
    exact ⟨hg y m₁ hm₁, (hM m.1).1 m.2⟩
  · intro y
    refine eq_of_eval_rich hP fun x => ?_
    rw [eval_evalSnd, ← eval_evalFst, hfst, h]

end Interpolation

end ContactRigidity
