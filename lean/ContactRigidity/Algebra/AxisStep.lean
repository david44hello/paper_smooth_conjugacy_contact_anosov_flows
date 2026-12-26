-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Algebra.AxisMatch

/-!
# The step at one weight

A linear change, two shears and one more balanced change on the second side make the linear
coefficients of weight `b` equal and the terms of weight `b` equal.
-/

@[expose] public section

open MvPolynomial
open scoped NNReal

namespace ContactRigidity

section Linear

variable {σ τ τ₁ : Type*} [Fintype σ] [Fintype τ] [Fintype τ₁]

theorem aeval_C_eq {σ τ : Type*} (z : σ → ℝ) (r : MvPolynomial σ ℝ) :
    aeval (fun s => (C (z s) : MvPolynomial τ ℝ)) r = C (eval z r) := by
  induction r using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f x hf => simp [hf]

omit [Fintype τ] in
theorem constantCoeff_linear (N : τ → τ₁ → ℝ) (P : MvPolynomial τ ℝ) :
    constantCoeff (aeval (fun t => ∑ s, C (N t s) * X s) P : MvPolynomial τ₁ ℝ) =
      constantCoeff P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f x hf => simp [hf]

theorem linPart_linear (N : τ → τ₁ → ℝ) (P : MvPolynomial τ ℝ) (s : τ₁) :
    linPart (aeval (fun t => ∑ s, C (N t s) * X s) P : MvPolynomial τ₁ ℝ) s =
      ∑ t, N t s * linPart P t := by
  classical
  rw [← constantCoeff_pderiv, pderiv_aeval_linear, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_mul, constantCoeff_C, constantCoeff_linear, constantCoeff_pderiv]

omit [Fintype τ] in
theorem killCompl_X_apply {j : σ → τ} (hj : Function.Injective j) (t : τ) [DecidableEq τ] :
    killCompl hj (X t : MvPolynomial τ ℝ) = ∑ s, if t = j s then X s else 0 := by
  by_cases ht : ∃ s, j s = t
  · obtain ⟨s, rfl⟩ := ht
    rw [Finset.sum_eq_single s]
    · have := killCompl_rename_app (R := ℝ) hj (X s)
      rw [rename_X] at this
      rw [this, ite_eq_left rfl]
    · intro s' _ hs'
      exact ite_eq_right fun h => hs' (hj h).symm
    · simp
  · rw [Finset.sum_eq_zero fun s _ => ite_eq_right fun h => ht ⟨s, h.symm⟩]
    have : t ∉ Set.range j := fun ⟨s, hs⟩ => ht ⟨s, hs⟩
    rw [killCompl, aeval_X, dite_eq_right this]

/-- A linear substitution that is the identity on the variables `j s` keeps the terms in these
variables. -/
theorem coeff_linear {j : σ → τ} (hj : Function.Injective j) {j₁ : σ → τ₁}
    (hj₁ : Function.Injective j₁) [DecidableEq τ] (N : τ → τ₁ → ℝ)
    (hN : ∀ t s, N t (j₁ s) = if t = j s then 1 else 0) (P : MvPolynomial τ ℝ) (m : σ →₀ ℕ) :
    (aeval (fun t => ∑ s, C (N t s) * X s) P : MvPolynomial τ₁ ℝ).coeff (m.mapDomain j₁) =
      P.coeff (m.mapDomain j) := by
  classical
  rw [← coeff_killCompl hj₁, ← coeff_killCompl hj]
  congr 2
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, algebraMap_eq, killCompl_C]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f t hf =>
    simp only [map_mul, aeval_X, hf]
    congr 1
    rw [map_sum, killCompl_X_apply hj]
    simp only [map_mul, killCompl_C, killCompl_X_apply hj₁, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single (j₁ s)]
    · rw [ite_eq_left rfl, hN]
      split_ifs <;> simp
    · intro s' _ hs'
      rw [ite_eq_right hs', mul_zero]
    · simp

end Linear

variable {ι σ τ : Type} [Fintype ι] [Fintype σ] [Fintype τ] {𝔭 𝔮 : Type*}

/-- The situation at weight `b` after the linear change: the variables of weight `b` on the
second side are named by those of the first side, and the axes of larger weight are reached by
the linear parts of the second family. -/
structure Stage (c b : ℝ≥0) (w : ι → ℝ≥0) (j : σ → ι) (F : 𝔭 → MvPolynomial ι ℝ)
    (G : 𝔮 → MvPolynomial ι ℝ) (ω : τ → ℝ≥0) (j' : σ → τ) (k : {i // w i = b} → τ)
    (F' : 𝔭 → MvPolynomial τ ℝ) (G' : 𝔮 → MvPolynomial τ ℝ) : Prop
    extends Matches c b w j F G ω j' F' G' where
  kinj : Function.Injective k
  kwt : ∀ i, ω (k i) = b
  kcov : ∀ t, ω t = b → ∃ i, k i = t
  axisF : ∀ t, b < ω t → ∃ x, OnAxis (linPart (F' x)) t
  axisG : ∀ t, b < ω t → ∃ y, OnAxis (linPart (G' y)) t

variable {c b : ℝ≥0} {w : ι → ℝ≥0} {j : σ → ι} {F : 𝔭 → MvPolynomial ι ℝ}
  {G : 𝔮 → MvPolynomial ι ℝ} {ω : τ → ℝ≥0} {j' : σ → τ} {k : {i // w i = b} → τ}
  {F' : 𝔭 → MvPolynomial τ ℝ} {G' : 𝔮 → MvPolynomial τ ℝ}

theorem Stage.swap (h : Stage c b w j F G ω j' k F' G') : Stage c b w j G F ω j' k G' F' where
  toMatches := h.toMatches.swap
  kinj := h.kinj
  kwt := h.kwt
  kcov := h.kcov
  axisF := h.axisG
  axisG := h.axisF

/-- At a label on an axis of the first side the equation at weight `b` expresses one linear
coefficient of the first family. -/
theorem Matches.half (h : Matches c b w j F G ω j' F' G') (hb : 0 < b) (hbc : b ≤ c) {y : 𝔮}
    {i : ι} (hi : w i = b) (hy : OnAxis (linPart (G y)) i) (x : 𝔭) :
    linPart (F x) i * linPart (G y) i +
      eval (linPart (F x) ∘ j) (cut h.inj (w ∘ j) (· = b) (G y)) =
    (∑ t : {t // ω t = b}, linPart (F' x) t.1 * linPart (G' y) t.1) +
      eval (linPart (F x) ∘ j) (cut h.inj' (w ∘ j) (· = b) (G' y)) := by
  classical
  have h1 := h.eqn hb hbc x y
  rw [h.swap.low_zero hy hi.ge, eval_zero_of_weight hb (fun m hm => weight_cut h.inj hm),
    eval_zero_of_weight hb (fun m hm => weight_cut h.inj' hm), add_zero, add_zero] at h1
  rw [← h1]
  congr 1
  rw [Finset.sum_eq_single (⟨i, hi⟩ : {i // w i = b})]
  · intro k _ hk
    rw [hy.2 k.1 fun hcon => hk (Subtype.ext hcon), mul_zero]
  · simp

end ContactRigidity
