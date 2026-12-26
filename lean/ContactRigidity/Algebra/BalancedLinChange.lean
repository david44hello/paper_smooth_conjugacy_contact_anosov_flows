-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Algebra.BalancedLin

/-!
# The balanced change of coordinates

The new potentials have no constant term, their terms of weight at most `b` and their linear
coefficients are computed, and the theorem on balanced changes follows.
-/

@[expose] public section

open MvPolynomial
open scoped NNReal

namespace ContactRigidity

namespace BalancedLin

variable {ι : Type*} [Fintype ι] {w : ι → ℝ≥0} {b c m₀ : ℝ≥0} {H : MvPolynomial (ι ⊕ ι) ℝ}

omit [Fintype ι] in
theorem constantCoeff_aeval_eq {κ : Type*} (f : κ → MvPolynomial ι ℝ) (P : MvPolynomial κ ℝ) :
    constantCoeff (aeval f P) = eval (fun k => constantCoeff (f k)) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f s hf => simp only [map_mul, aeval_X, eval_X, hf]

omit [Fintype ι] in
theorem constantCoeff_aeval_zero {κ : Type*} {f : κ → MvPolynomial ι ℝ}
    (hf : ∀ k, constantCoeff (f k) = 0) (P : MvPolynomial κ ℝ) :
    constantCoeff (aeval f P) = constantCoeff P := by
  rw [constantCoeff_aeval_eq]
  simp only [hf]
  exact congrArg (fun g : MvPolynomial κ ℝ →+* ℝ => g P) eval_zero'

theorem constantCoeff_eq_of_sub_mem {P Q : MvPolynomial ι ℝ} (h : P - Q ∈ topIdeal w c) :
    constantCoeff P = constantCoeff Q := by
  have := constantCoeff_of_mem_topIdeal h
  rwa [map_sub, sub_eq_zero] at this

theorem dFst_mem_lowIdeal (hH : IsBalanced w b H)
    (hdeg : ∀ m, H.coeff m ≠ 0 → 2 ≤ ∑ i, m (.inl i)) (σ : ι → MvPolynomial ι ℝ) (k : ι) :
    dFst H σ X k ∈ lowIdeal w b := aeval_mem_of_snd _ fun m hm => by
  have := prod_pow_mem_lowIdeal (w := w) (X_mem_lowIdeal w) fun i => m (.inr i)
  rwa [(coeff_pderiv_inl hH hdeg k hm).2.1] at this

theorem prod_snd_mem (hH : IsBalanced w b H) (m : ι ⊕ ι →₀ ℕ) (hm : H.coeff m ≠ 0) :
    ∏ i, (X i : MvPolynomial ι ℝ) ^ m (.inr i) ∈ lowIdeal w b := by
  have := prod_pow_mem_lowIdeal (w := w) (X_mem_lowIdeal w) fun i => m (.inr i)
  rwa [(hH m hm).2] at this

theorem prod_fst_mem (hH : IsBalanced w b H) {s : ι → MvPolynomial ι ℝ}
    (hs : ∀ i, s i ∈ lowIdeal w (w i)) (m : ι ⊕ ι →₀ ℕ) (hm : H.coeff m ≠ 0) :
    ∏ i, s i ^ m (.inl i) ∈ lowIdeal w b := by
  have := prod_pow_mem_lowIdeal hs fun i => m (.inl i)
  rwa [(hH m hm).1] at this

/-! ### The first potential -/

section First

variable {F : MvPolynomial ι ℝ} {σ : ι → MvPolynomial ι ℝ}

theorem constantCoeff_dFst (hb : 0 < b) (hH : IsBalanced w b H)
    (hdeg : ∀ m, H.coeff m ≠ 0 → 2 ≤ ∑ i, m (.inl i)) (k : ι) :
    constantCoeff (dFst H σ X k) = 0 :=
  constantCoeff_of_mem_lowIdeal hb (dFst_mem_lowIdeal hH hdeg σ k)

theorem constantCoeff_sol (hb : 0 < b) (hH : IsBalanced w b H)
    (hdeg : ∀ m, H.coeff m ≠ 0 → 2 ≤ ∑ i, m (.inl i)) (h : SolFst w c H F σ) (i : ι) :
    constantCoeff (σ i) = linPart F i := by
  classical
  rw [constantCoeff_eq_of_sub_mem (h i), constantCoeff_aeval_zero, constantCoeff_pderiv]
  intro k
  rw [map_add, constantCoeff_X, constantCoeff_dFst hb hH hdeg, add_zero]

theorem constantCoeff_newFst (hb : 0 < b) (hH : IsBalanced w b H)
    (hdeg : ∀ m, H.coeff m ≠ 0 → 2 ≤ ∑ i, m (.inl i)) (hF : constantCoeff F = 0) :
    constantCoeff (newFst H F σ) = 0 := by
  have h1 : constantCoeff (aeval (Sum.elim σ X) H : MvPolynomial ι ℝ) = 0 :=
    constantCoeff_of_mem_lowIdeal hb (aeval_mem_of_snd _ (prod_snd_mem hH))
  rw [newFst, map_add, map_sub, h1, constantCoeff_aeval_zero, hF, map_sum]
  · simp [constantCoeff_dFst hb hH hdeg]
  · intro k
    rw [map_add, constantCoeff_X, constantCoeff_dFst hb hH hdeg, add_zero]

theorem newFst_sub_mem (hm₀ : 0 < m₀) (hm : ∀ i, m₀ ≤ w i) (hb : 0 < b) (hH : IsBalanced w b H)
    (hdeg : ∀ m, H.coeff m ≠ 0 → 2 ≤ ∑ i, m (.inl i)) (h : SolFst w c H F σ) :
    newFst H F σ - F - evalFst H (linPart F) ∈ topIdeal w b := by
  classical
  have h1 := aeval_sub_sub_sum_mem (𝕜 := ℝ) (lowIdeal w b) (x := fun k => X k + dFst H σ X k)
    (y := X) (fun k => by rw [add_sub_cancel_left]; exact dFst_mem_lowIdeal hH hdeg σ k) F
  simp only [add_sub_cancel_left, aeval_X_left_apply] at h1
  have h1' := lowIdeal_le_topIdeal w (lt_add_of_pos_right b hb) (lowIdeal_mul_le w b b h1)
  have hbm : lowIdeal w m₀ * lowIdeal w b ≤ topIdeal w b :=
    (lowIdeal_mul_le w m₀ b).trans (lowIdeal_le_topIdeal w (lt_add_of_pos_left b hm₀))
  have h2 : ∑ k, (pderiv k F - σ k) * dFst H σ X k ∈ topIdeal w b := by
    refine Ideal.sum_mem _ fun k _ => hbm (Ideal.mul_mem_mul ?_ (dFst_mem_lowIdeal hH hdeg σ k))
    refine mem_lowIdeal_of_constantCoeff hm ?_
    rw [map_sub, constantCoeff_pderiv, constantCoeff_sol hb hH hdeg h, sub_self]
  have h3 : aeval (Sum.elim σ X) H - evalFst H (linPart F) ∈ topIdeal w b := by
    refine hbm (aeval_fst_sub_mem (lowIdeal w m₀) (lowIdeal w b) (fun i => ?_) (prod_snd_mem hH))
    refine mem_lowIdeal_of_constantCoeff hm ?_
    rw [map_sub, constantCoeff_C, constantCoeff_sol hb hH hdeg h, sub_self]
  have h4 : newFst H F σ - F - evalFst H (linPart F) =
      (aeval (fun k => X k + dFst H σ X k) F - F - ∑ k, dFst H σ X k * pderiv k F) +
        ∑ k, (pderiv k F - σ k) * dFst H σ X k +
        (aeval (Sum.elim σ X) H - evalFst H (linPart F)) := by
    have h5 : ∀ k, (pderiv k F - σ k) * dFst H σ X k =
        dFst H σ X k * pderiv k F - σ k * dFst H σ X k := fun k => by ring
    rw [newFst]
    simp only [h5, Finset.sum_sub_distrib]
    ring
  rw [h4]
  exact Ideal.add_mem _ (Ideal.add_mem _ h1' h2) h3

theorem linPart_newFst (hb : 0 < b) (hH : IsBalanced w b H)
    (hdeg : ∀ m, H.coeff m ≠ 0 → 2 ≤ ∑ i, m (.inl i)) (h : SolFst w c H F σ) (i : ι) :
    linPart (newFst H F σ) i = linPart F i + linPart (evalFst H (linPart F)) i := by
  classical
  rw [← constantCoeff_pderiv, constantCoeff_eq_of_sub_mem (pderiv_newFst h i), map_add,
    constantCoeff_sol hb hH hdeg h]
  congr 1
  have h1 : pderiv i (evalFst H (linPart F)) =
      aeval (Sum.elim (fun i => C (linPart F i)) X) (pderiv (.inr i) H) := by
    rw [evalFst, pderiv_aeval_eq, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, pderiv_C, mul_zero, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [pderiv_X_of_ne hk]
    · simp
  rw [← constantCoeff_pderiv, h1, dSnd, constantCoeff_aeval_eq, constantCoeff_aeval_eq]
  congr 2
  funext x
  rcases x with k | k
  · simp [constantCoeff_sol hb hH hdeg h]
  · simp

end First

/-! ### The second potential -/

section Second

variable {G : MvPolynomial ι ℝ} {s u : ι → MvPolynomial ι ℝ}

theorem X_sub_mem (hbc : b ≤ c) (hH : IsBalanced w b H)
    (hdeg : ∀ m, H.coeff m ≠ 0 → 2 ≤ ∑ i, m (.inl i)) (h : SolSnd w c H G s u) (k : ι) :
    s k - X k ∈ lowIdeal w b := by
  have h1 := lowIdeal_anti w hbc (topIdeal_le_lowIdeal w c (h.fst k))
  have h2 := (dSnd_mem_lowIdeal hH hdeg (u := u) h.low k).1
  have h3 : s k - X k = s k - (X k - dSnd H s u k) - dSnd H s u k := by ring
  rw [h3]
  exact Ideal.sub_mem _ h1 h2

theorem constantCoeff_solS (hw : ∀ i, 0 < w i) (h : SolSnd w c H G s u) (k : ι) :
    constantCoeff (s k) = 0 := constantCoeff_of_mem_lowIdeal (hw k) (h.low k)

theorem constantCoeff_solU (hw : ∀ i, 0 < w i) (hH : IsBalanced w b H)
    (hdeg : ∀ m, H.coeff m ≠ 0 → 2 ≤ ∑ i, m (.inl i)) (h : SolSnd w c H G s u) (k : ι) :
    constantCoeff (u k) = linPart G k := by
  classical
  have h1 : dFst H s u k ∈ RingHom.ker (constantCoeff : MvPolynomial ι ℝ →+* ℝ) := by
    refine aeval_mem_of_fst _ fun m hm => ?_
    have h2 := (coeff_pderiv_inl hH hdeg k hm).2.2
    obtain ⟨i, hi⟩ : ∃ i, m (.inl i) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      simp [hcon] at h2
    rw [RingHom.mem_ker, map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [map_pow, constantCoeff_solS hw h, zero_pow hi]
  rw [RingHom.mem_ker] at h1
  rw [constantCoeff_eq_of_sub_mem (h.snd k), map_sub, h1, sub_zero,
    constantCoeff_aeval_zero (constantCoeff_solS hw h), constantCoeff_pderiv]

theorem constantCoeff_newSnd (hw : ∀ i, 0 < w i) (hb : 0 < b) (hH : IsBalanced w b H)
    (h : SolSnd w c H G s u) (hG : constantCoeff G = 0) :
    constantCoeff (newSnd H G s u) = 0 := by
  have h1 : constantCoeff (aeval (Sum.elim s u) H : MvPolynomial ι ℝ) = 0 :=
    constantCoeff_of_mem_lowIdeal hb (aeval_mem_of_fst _ (prod_fst_mem hH h.low))
  rw [newSnd, map_sub, map_add, h1, constantCoeff_aeval_zero (constantCoeff_solS hw h), hG,
    map_sum]
  simp [constantCoeff_solS hw h]

/-- The change of `H` when the arguments of the first group change by terms of weight `b`. -/
theorem aeval_first_change (hm : ∀ i, m₀ ≤ w i) (hbc : b ≤ c) (hH : IsBalanced w b H)
    (hdeg : ∀ m, H.coeff m ≠ 0 → 2 ≤ ∑ i, m (.inl i)) (h : SolSnd w c H G s u) :
    aeval (Sum.elim s u) H - aeval (Sum.elim X u) H ∈ lowIdeal w b * lowIdeal w m₀ := by
  obtain ⟨E, hE⟩ : ∃ E : ℕ → Ideal (MvPolynomial ι ℝ),
      ∀ d, E d = lowIdeal w b * lowIdeal w m₀ ^ (d - 1) := ⟨_, fun _ => rfl⟩
  have h1 := aeval_sub_mem_of_degree (lowIdeal w m₀) E
    (fun d e => by
      rw [hE, hE, mul_assoc, ← pow_add]
      exact Ideal.mul_mono_right (Ideal.pow_le_pow_right (by omega)))
    (fun d e hde => by
      rw [hE, hE]
      exact Ideal.mul_mono_right (Ideal.pow_le_pow_right (by omega)))
    (x := s) (x' := X) (y := u) (y' := u) (fun i => lowIdeal_anti w (hm i) (h.low i))
    (fun i => lowIdeal_anti w (hm i) (X_mem_lowIdeal w i))
    (fun i => by
      rw [hE, Nat.sub_self, pow_zero, mul_one]
      exact X_sub_mem hbc hH hdeg h i)
    (fun i => by rw [sub_self]; exact Ideal.zero_mem _) hdeg
  rw [hE] at h1
  simpa using h1

theorem newSnd_sub_mem (hw : ∀ i, 0 < w i) (hm₀ : 0 < m₀) (hm : ∀ i, m₀ ≤ w i) (hb : 0 < b)
    (hbc : b ≤ c) (hH : IsBalanced w b H) (hdeg : ∀ m, H.coeff m ≠ 0 → 2 ≤ ∑ i, m (.inl i))
    (h : SolSnd w c H G s u) :
    newSnd H G s u - G + evalSnd H (linPart G) ∈ topIdeal w b := by
  classical
  have h1 := aeval_sub_sub_sum_mem (𝕜 := ℝ) (lowIdeal w b) (x := s) (y := X)
    (X_sub_mem hbc hH hdeg h) G
  simp only [aeval_X_left_apply] at h1
  have h1' := lowIdeal_le_topIdeal w (lt_add_of_pos_right b hb) (lowIdeal_mul_le w b b h1)
  have hbm : lowIdeal w m₀ * lowIdeal w b ≤ topIdeal w b :=
    (lowIdeal_mul_le w m₀ b).trans (lowIdeal_le_topIdeal w (lt_add_of_pos_left b hm₀))
  have h2 : ∑ k, (pderiv k G - u k) * (s k - X k) ∈ topIdeal w b := by
    refine Ideal.sum_mem _ fun k _ => hbm (Ideal.mul_mem_mul ?_ (X_sub_mem hbc hH hdeg h k))
    refine mem_lowIdeal_of_constantCoeff hm ?_
    rw [map_sub, constantCoeff_pderiv, constantCoeff_solU hw hH hdeg h, sub_self]
  have h3 : aeval (Sum.elim X u) H - evalSnd H (linPart G) ∈ topIdeal w b := by
    refine hbm (aeval_snd_sub_mem (lowIdeal w m₀) (lowIdeal w b) (fun i => ?_)
      (prod_fst_mem hH (X_mem_lowIdeal w)))
    refine mem_lowIdeal_of_constantCoeff hm ?_
    rw [map_sub, constantCoeff_C, constantCoeff_solU hw hH hdeg h, sub_self]
  have h4 := aeval_first_change hm hbc hH hdeg h
  rw [mul_comm] at h4
  have h5 : newSnd H G s u - G + evalSnd H (linPart G) =
      (aeval s G - G - ∑ k, (s k - X k) * pderiv k G) +
        ∑ k, (pderiv k G - u k) * (s k - X k) -
        (aeval (Sum.elim s u) H - aeval (Sum.elim X u) H) -
        (aeval (Sum.elim X u) H - evalSnd H (linPart G)) := by
    have h6 : ∀ k, (pderiv k G - u k) * (s k - X k) =
        (s k - X k) * pderiv k G + (X k - s k) * u k := fun k => by ring
    rw [newSnd]
    simp only [h6, Finset.sum_add_distrib]
    ring
  rw [h5]
  exact Ideal.sub_mem _ (Ideal.sub_mem _ (Ideal.add_mem _ h1' h2) (hbm h4)) h3

theorem linPart_newSnd (hw : ∀ i, 0 < w i) (hH : IsBalanced w b H)
    (hdeg : ∀ m, H.coeff m ≠ 0 → 2 ≤ ∑ i, m (.inl i)) (h : SolSnd w c H G s u) (i : ι) :
    linPart (newSnd H G s u) i = linPart G i := by
  classical
  rw [← constantCoeff_pderiv, constantCoeff_eq_of_sub_mem (pderiv_newSnd h i),
    constantCoeff_solU hw hH hdeg h]

end Second

end BalancedLin

open BalancedLin in
/-- **Balanced changes of coordinates**, with their effect on the linear coefficients of all
weights: the first potential gains the linear part of `H (p, X)`, and the linear part of the
second potential stays. -/
theorem exists_balanced_change_linPart {ι : Type*} [Fintype ι] (c : ℝ≥0) (w : ι → ℝ≥0)
    (hw : ∀ i, 0 < w i) {b : ℝ≥0} (hb : 0 < b) (hbc : b ≤ c) (H : MvPolynomial (ι ⊕ ι) ℝ)
    (hH : IsBalanced w b H) (hdeg : ∀ m, H.coeff m ≠ 0 → 2 ≤ ∑ i, m (.inl i)) :
    ∃ Φ Ψ : MvPolynomial ι ℝ → MvPolynomial ι ℝ,
      (∀ F G, constantCoeff F = 0 → constantCoeff G = 0 → SameStat c w F G w (Φ F) (Ψ G)) ∧
      (∀ F, constantCoeff F = 0 → constantCoeff (Φ F) = 0 ∧
        HigherThan w b (Φ F - F - evalFst H (linPart F)) ∧
        ∀ i, linPart (Φ F) i = linPart F i + linPart (evalFst H (linPart F)) i) ∧
      (∀ G, constantCoeff G = 0 → constantCoeff (Ψ G) = 0 ∧
        HigherThan w b (Ψ G - G + evalSnd H (linPart G)) ∧
        ∀ i, linPart (Ψ G) i = linPart G i) := by
  obtain ⟨m₀, hm₀, hm⟩ := exists_pos_le_weights w hw
  choose σ hσ using exists_solFst hw hb hH hdeg c
  choose s u hsu using exists_solSnd hw hH hdeg c
  exact ⟨fun F => newFst H F (σ F), fun G => newSnd H G (s G) (u G),
    fun F G _ _ => sameStat_new hw hH hdeg (hσ F) (hsu G),
    fun F hF => ⟨constantCoeff_newFst hb hH hdeg hF, newFst_sub_mem hm₀ hm hb hH hdeg (hσ F),
      linPart_newFst hb hH hdeg (hσ F)⟩,
    fun G hG => ⟨constantCoeff_newSnd hw hb hH (hsu G) hG,
      newSnd_sub_mem hw hm₀ hm hb hbc hH hdeg (hsu G), linPart_newSnd hw hH hdeg (hsu G)⟩⟩

/-- The theorem on balanced changes without the statement on the linear coefficients. -/
theorem exists_balanced_change_of_linPart {ι : Type*} [Fintype ι] (c : ℝ≥0) (w : ι → ℝ≥0)
    (hw : ∀ i, 0 < w i) {b : ℝ≥0} (hb : 0 < b)
    (hbc : b ≤ c) (H : MvPolynomial (ι ⊕ ι) ℝ) (hH : IsBalanced w b H)
    (hdeg : ∀ m, H.coeff m ≠ 0 → 2 ≤ ∑ i, m (.inl i)) :
    ∃ Φ Ψ : MvPolynomial ι ℝ → MvPolynomial ι ℝ,
      (∀ F G, constantCoeff F = 0 → constantCoeff G = 0 → SameStat c w F G w (Φ F) (Ψ G)) ∧
      (∀ F, constantCoeff F = 0 → constantCoeff (Φ F) = 0 ∧
        HigherThan w b (Φ F - F - evalFst H (linPart F))) ∧
      (∀ G, constantCoeff G = 0 → constantCoeff (Ψ G) = 0 ∧
        HigherThan w b (Ψ G - G + evalSnd H (linPart G))) := by
  obtain ⟨Φ, Ψ, h1, h2, h3⟩ := exists_balanced_change_linPart c w hw hb hbc H hH hdeg
  exact ⟨Φ, Ψ, h1, fun F hF => ⟨(h2 F hF).1, (h2 F hF).2.1⟩,
    fun G hG => ⟨(h3 G hG).1, (h3 G hG).2.1⟩⟩

end ContactRigidity
