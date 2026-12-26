-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Algebra.Filtration

/-!
# The stationary value at one weight
-/

@[expose] public section

open MvPolynomial
open scoped NNReal

namespace ContactRigidity

/-- **The coefficient at one weight.** The variables are split into those of weight below `b` and
those of weight at least `b`. The potentials are changed only by terms `F₁, G₁` of weight at least
`b`. Then the stationary value does not change below `b`, and at `b` it changes by
`∑ p_k q_k` over the new variables of weight `b`, plus the new terms of weight `b` in the old
variables, evaluated at the opposite linear coefficients. -/
theorem coeff_critValue_eq {σ κ : Type*} [Fintype σ] [Fintype κ] (c : ℝ≥0) (w : σ → ℝ≥0)
    (v : κ → ℝ≥0) (hw : ∀ i, 0 < w i) {b : ℝ≥0} (hb : 0 < b) (hbc : b ≤ c)
    (hwb : ∀ i, w i < b) (hvb : ∀ k, b ≤ v k) (F₀ G₀ : MvPolynomial σ ℝ)
    (F₁ G₁ : MvPolynomial (σ ⊕ κ) ℝ) (hF₁ : AtLeast (Sum.elim w v) b F₁)
    (hG₁ : AtLeast (Sum.elim w v) b G₁) {a u : σ ⊕ κ → TimeRing ℝ} {a₀ u₀ : σ → TimeRing ℝ}
    (h : IsCritMod c (Sum.elim w v) (rename Sum.inl F₀ + F₁) (rename Sum.inl G₀ + G₁) a u)
    (h₀ : IsCritMod c w F₀ G₀ a₀ u₀) :
    (∀ e < b, (critValue (Sum.elim w v) (rename Sum.inl F₀ + F₁) (rename Sum.inl G₀ + G₁) a u
        - critValue w F₀ G₀ a₀ u₀).coeff e = 0) ∧
    (critValue (Sum.elim w v) (rename Sum.inl F₀ + F₁) (rename Sum.inl G₀ + G₁) a u
        - critValue w F₀ G₀ a₀ u₀).coeff b =
      (∑ k with v k = b, linPart F₁ (.inr k) * linPart G₁ (.inr k)) +
      (∑ m ∈ F₁.support with monWeight (Sum.elim w v) m = b ∧ ∀ k, m (.inr k) = 0,
        F₁.coeff m * ∏ i, linPart G₀ i ^ m (.inl i)) +
      ∑ m ∈ G₁.support with monWeight (Sum.elim w v) m = b ∧ ∀ k, m (.inr k) = 0,
        G₁.coeff m * ∏ i, linPart F₀ i ^ m (.inl i) := by
  classical
  set W : σ ⊕ κ → ℝ≥0 := Sum.elim w v with hWdef
  have hW : ∀ i, 0 < W i := by
    rintro (i | k)
    · exact hw i
    · exact hb.trans_le (hvb k)
  -- values of the renamed potentials
  have hren : ∀ (x : σ ⊕ κ → TimeRing ℝ) (Q : MvPolynomial σ ℝ),
      aeval (dil W x) (rename Sum.inl Q) = aeval (dil w fun i => x (.inl i)) Q := by
    intro x Q
    rw [aeval_rename]; rfl
  have hinj : Function.Injective (Sum.inl : σ → σ ⊕ κ) := Sum.inl_injective
  -- one side of the critical equations
  have side : ∀ (P₀ : MvPolynomial σ ℝ) (P₁ : MvPolynomial (σ ⊕ κ) ℝ), AtLeast W b P₁ →
      ∀ (x y : σ ⊕ κ → TimeRing ℝ) (x₀ y₀ : σ → TimeRing ℝ),
      (∀ i, x i - aeval (dil W y) (pderiv i (rename Sum.inl P₀ + P₁)) ∈ highIdeal ℝ c) →
      (∀ i, x₀ i - aeval (dil w y₀) (pderiv i P₀) ∈ highIdeal ℝ c) →
      ∀ (e : ℝ≥0) (i : σ),
      (∀ j, tpow ℝ (w j) * (y (.inl j) - y₀ j) ∈ filIdeal ℝ c e) →
      x (.inl i) - x₀ i ∈ filIdeal ℝ c (min e (b - w i)) := by
    intro P₀ P₁ hP₁ x y x₀ y₀ hx hx₀ e i hy
    have h1 := hx (.inl i)
    have h2 := hx₀ i
    have h3 : aeval (dil w fun j => y (.inl j)) (pderiv i P₀) - aeval (dil w y₀) (pderiv i P₀)
        ∈ filIdeal ℝ c e :=
      aeval_sub_mem _ (fun j => by simpa [dil, mul_sub] using hy j) _
    have h4 : aeval (dil W y) (pderiv (.inl i) P₁) ∈ filIdeal ℝ c (b - w i) :=
      aeval_dil_mem (atLeast_pderiv hP₁ (.inl i)) y
    have h5 : x (.inl i) - x₀ i =
        (x (.inl i) - aeval (dil W y) (pderiv (.inl i) (rename Sum.inl P₀ + P₁)))
        - (x₀ i - aeval (dil w y₀) (pderiv i P₀))
        + (aeval (dil w fun j => y (.inl j)) (pderiv i P₀) - aeval (dil w y₀) (pderiv i P₀))
        + aeval (dil W y) (pderiv (.inl i) P₁) := by
      rw [map_add, map_add, pderiv_rename hinj, hren]; ring
    rw [h5]
    refine Ideal.add_mem _ (Ideal.add_mem _ ?_ (filIdeal_anti c (min_le_left _ _) h3))
      (filIdeal_anti c (min_le_right _ _) h4)
    exact highIdeal_le_filIdeal c _ (Ideal.sub_mem _ h1 h2)
  -- the differences, multiplied by the dilation, start at exponent `b`
  obtain ⟨m, hm, hmw⟩ := exists_pos_le_weights w hw
  have iter : ∀ n : ℕ,
      (∀ i, tpow ℝ (w i) * (a (.inl i) - a₀ i) ∈ filIdeal ℝ c (min (n • m) b)) ∧
      ∀ i, tpow ℝ (w i) * (u (.inl i) - u₀ i) ∈ filIdeal ℝ c (min (n • m) b) := by
    have gain : ∀ (n : ℕ) (i : σ) (z : TimeRing ℝ),
        z ∈ filIdeal ℝ c (min (min (n • m) b) (b - w i)) →
        tpow ℝ (w i) * z ∈ filIdeal ℝ c (min ((n + 1) • m) b) := by
      intro n i z hz
      refine filIdeal_anti c ?_ (tpow_mul_mem_filIdeal (le_refl (w i)) hz)
      have hle : w i ≤ b := (hwb i).le
      rw [succ_nsmul]
      rcases le_total (min (n • m) b) (b - w i) with hc1 | hc1
      · rw [min_eq_left hc1]
        rcases le_total (n • m) b with hc2 | hc2
        · rw [min_eq_left hc2]
          exact (min_le_left _ _).trans (add_le_add le_rfl (hmw i))
        · rw [min_eq_right hc2]
          exact (min_le_right _ _).trans (le_add_of_nonneg_right (by positivity))
      · rw [min_eq_right hc1, tsub_add_cancel_of_le hle]
        exact min_le_right _ _
    intro n
    induction n with
    | zero =>
      have : min ((0 : ℕ) • m) b = 0 := by simp
      rw [this]
      exact ⟨fun i => mem_filIdeal_zero c _, fun i => mem_filIdeal_zero c _⟩
    | succ n ih =>
      exact ⟨fun i => gain n i _ (side F₀ F₁ hF₁ a u a₀ u₀ h.left h₀.left _ i ih.2),
        fun i => gain n i _ (side G₀ G₁ hG₁ u a u₀ a₀ h.right h₀.right _ i ih.1)⟩
  obtain ⟨N, hN⟩ := exists_lt_nsmul hm b
  have hda : ∀ i, tpow ℝ (w i) * (a (.inl i) - a₀ i) ∈ filIdeal ℝ c b := by
    have := (iter N).1; rwa [min_eq_right hN.le] at this
  have hdu : ∀ i, tpow ℝ (w i) * (u (.inl i) - u₀ i) ∈ filIdeal ℝ c b := by
    have := (iter N).2; rwa [min_eq_right hN.le] at this
  have hu1 : ∀ i, u (.inl i) - u₀ i ∈ filIdeal ℝ c (b - w i) := by
    intro i
    have := side G₀ G₁ hG₁ u a u₀ a₀ h.right h₀.right _ i hda
    rwa [min_eq_right tsub_le_self] at this
  -- the remainder has only exponents larger than `b`
  have h2b : filIdeal ℝ c b * filIdeal ℝ c b ≤ highIdeal ℝ b :=
    Ideal.mul_le.2 fun x hx y hy =>
      filIdeal_le_highIdeal' hbc (lt_add_of_pos_left b hb) (mul_mem_filIdeal hx hy)
  have second : ∀ (P : MvPolynomial σ ℝ) (x x₀ z₀ : σ → TimeRing ℝ),
      (∀ i, tpow ℝ (w i) * (x i - x₀ i) ∈ filIdeal ℝ c b) →
      (∀ i, z₀ i - aeval (dil w x₀) (pderiv i P) ∈ highIdeal ℝ c) →
      aeval (dil w x) P - aeval (dil w x₀) P - ∑ i, tpow ℝ (w i) * (x i - x₀ i) * z₀ i
        ∈ highIdeal ℝ b := by
    intro P x x₀ z₀ hx hz
    have h1 := h2b (aeval_sub_sub_sum_mem (filIdeal ℝ c b) (x := dil w x) (y := dil w x₀)
      (fun i => by simpa [dil, mul_sub] using hx i) P)
    have h2 : ∑ i, tpow ℝ (w i) * (x i - x₀ i) * (z₀ i - aeval (dil w x₀) (pderiv i P))
        ∈ highIdeal ℝ b :=
      Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (highIdeal_anti hbc (hz i))
    have h3 : aeval (dil w x) P - aeval (dil w x₀) P - ∑ i, tpow ℝ (w i) * (x i - x₀ i) * z₀ i =
        (aeval (dil w x) P - aeval (dil w x₀) P
          - ∑ i, (dil w x i - dil w x₀ i) * aeval (dil w x₀) (pderiv i P))
        - ∑ i, tpow ℝ (w i) * (x i - x₀ i) * (z₀ i - aeval (dil w x₀) (pderiv i P)) := by
      have : ∑ i, tpow ℝ (w i) * (x i - x₀ i) * (z₀ i - aeval (dil w x₀) (pderiv i P)) =
          ∑ i, tpow ℝ (w i) * (x i - x₀ i) * z₀ i
          - ∑ i, (dil w x i - dil w x₀ i) * aeval (dil w x₀) (pderiv i P) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by simp only [dil]; ring
      rw [this]; ring
    rw [h3]
    exact Ideal.sub_mem _ h1 h2
  have hquad : ∑ i, tpow ℝ (w i) * (a (.inl i) - a₀ i) * (u (.inl i) - u₀ i) ∈ highIdeal ℝ b := by
    refine Ideal.sum_mem _ fun i _ => ?_
    refine filIdeal_le_highIdeal' hbc ?_ (mul_mem_filIdeal (hda i) (hu1 i))
    exact lt_add_of_pos_right b (tsub_pos_of_lt (hwb i))
  set V := critValue W (rename Sum.inl F₀ + F₁) (rename Sum.inl G₀ + G₁) a u with hV
  set V₀ := critValue w F₀ G₀ a₀ u₀ with hV₀
  have hrem : V - V₀ - (aeval (dil W u) F₁ + aeval (dil W a) G₁
      - ∑ k, tpow ℝ (v k) * (a (.inr k) * u (.inr k))) ∈ highIdeal ℝ b := by
    have h1 := second F₀ (fun i => u (.inl i)) u₀ a₀ hdu h₀.left
    have h2 := second G₀ (fun i => a (.inl i)) a₀ u₀ hda h₀.right
    have h3 := Ideal.sub_mem _ (Ideal.add_mem _ h1 h2) hquad
    convert h3 using 1
    have h4 : ∑ i, tpow ℝ (w i) * a (.inl i) * u (.inl i) =
        ∑ i, tpow ℝ (w i) * a₀ i * u₀ i + ∑ i, tpow ℝ (w i) * (u (.inl i) - u₀ i) * a₀ i
        + ∑ i, tpow ℝ (w i) * (a (.inl i) - a₀ i) * u₀ i
        + ∑ i, tpow ℝ (w i) * (a (.inl i) - a₀ i) * (u (.inl i) - u₀ i) := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h5 : ∑ i, tpow ℝ (W i) * a i * u i = ∑ i, tpow ℝ (w i) * a (.inl i) * u (.inl i)
        + ∑ k, tpow ℝ (v k) * (a (.inr k) * u (.inr k)) := by
      rw [Fintype.sum_sum_type]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by simp only [hWdef, Sum.elim_inr]; ring
    simp only [hV, hV₀, critValue, h5, h4, map_add, hren]
    ring
  -- the constant terms
  have hlinF : ∀ i : σ, linPart F₁ (.inl i) = 0 := by
    intro i
    by_contra hne
    have := hF₁ _ hne
    simp only [monWeight] at this
    rw [Finset.sum_eq_single (Sum.inl i) (by
      intro j _ hj; simp [Ne.symm hj]) (by simp)] at this
    simp [hWdef] at this
    exact absurd this (not_le.2 (hwb i))
  have hlinG : ∀ i : σ, linPart G₁ (.inl i) = 0 := by
    intro i
    by_contra hne
    have := hG₁ _ hne
    simp only [monWeight] at this
    rw [Finset.sum_eq_single (Sum.inl i) (by
      intro j _ hj; simp [Ne.symm hj]) (by simp)] at this
    simp [hWdef] at this
    exact absurd this (not_le.2 (hwb i))
  have hlinren : ∀ (P : MvPolynomial σ ℝ) (Q : MvPolynomial (σ ⊕ κ) ℝ) (k : κ),
      linPart (rename Sum.inl P + Q) (.inr k) = linPart Q (.inr k) := by
    intro P Q k
    have h1 : constantCoeff (pderiv (Sum.inr k) (rename Sum.inl P : MvPolynomial (σ ⊕ κ) ℝ)) =
        0 := by
      rw [pderiv_eq_zero_of_notMem_vars, map_zero]
      intro hmem
      have := vars_rename (Sum.inl : σ → σ ⊕ κ) P hmem
      simp at this
    rw [constantCoeff_pderiv] at h1
    have h2 : linPart (rename Sum.inl P + Q) (.inr k)
        = linPart (rename Sum.inl P : MvPolynomial (σ ⊕ κ) ℝ) (.inr k) + linPart Q (.inr k) := by
      simp [linPart]
    rw [h2, h1, zero_add]
  have hlinren' : ∀ (P : MvPolynomial σ ℝ) (Q : MvPolynomial (σ ⊕ κ) ℝ) (i : σ),
      linPart Q (.inl i) = 0 → linPart (rename Sum.inl P + Q) (.inl i) = linPart P i := by
    intro P Q i hQ
    have h2 : linPart (rename Sum.inl P + Q) (.inl i)
        = linPart (rename Sum.inl P : MvPolynomial (σ ⊕ κ) ℝ) (.inl i) + linPart Q (.inl i) := by
      simp [linPart]
    rw [h2, hQ, add_zero, ← constantCoeff_pderiv, pderiv_rename hinj, constantCoeff_rename,
      constantCoeff_pderiv]
  have hua : ∀ k, constTerm ℝ (u (.inr k)) = linPart G₁ (.inr k) := fun k => by
    rw [h.constTerm_right hW, hlinren]
  have haa : ∀ k, constTerm ℝ (a (.inr k)) = linPart F₁ (.inr k) := fun k => by
    rw [h.constTerm_left hW, hlinren]
  have hus : ∀ i, constTerm ℝ (u (.inl i)) = linPart G₀ i := fun i => by
    rw [h.constTerm_right hW, hlinren' _ _ _ (hlinG i)]
  have has : ∀ i, constTerm ℝ (a (.inl i)) = linPart F₀ i := fun i => by
    rw [h.constTerm_left hW, hlinren' _ _ _ (hlinF i)]
  -- the terms of weight `b` of a polynomial of weight at least `b`
  have split : ∀ (P : MvPolynomial (σ ⊕ κ) ℝ), AtLeast W b P → ∀ x : σ ⊕ κ → TimeRing ℝ,
      (aeval (dil W x) P).coeff b =
          (∑ k with v k = b, linPart P (.inr k) * constTerm ℝ (x (.inr k)))
        + ∑ m ∈ P.support with monWeight W m = b ∧ ∀ k, m (.inr k) = 0,
            P.coeff m * ∏ i, constTerm ℝ (x (.inl i)) ^ m (.inl i) := by
    intro P hP x
    rw [coeff_aeval_dil hP]
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun m : σ ⊕ κ →₀ ℕ => ¬ ∀ k, m (.inr k) = 0)]
    congr 1
    · -- monomials with a variable of the second kind are linear
      have hsingle : ∀ m : σ ⊕ κ →₀ ℕ, monWeight W m = b → (¬ ∀ k, m (.inr k) = 0) →
          ∃ k, v k = b ∧ m = Finsupp.single (.inr k) 1 := by
        intro m hmb hmk
        push Not at hmk
        obtain ⟨k, hk⟩ := hmk
        have h1 : m = (m - Finsupp.single (.inr k) 1) + Finsupp.single (.inr k) 1 := by
          rw [tsub_add_cancel_of_le]
          rw [Finsupp.single_le_iff]; omega
        have h2 : monWeight W (m - Finsupp.single (.inr k) 1) + v k = b := by
          rw [← hmb]; conv_rhs => rw [h1, monWeight_add_single]
          rfl
        have h3 : monWeight W (m - Finsupp.single (.inr k) 1) = 0 := by
          have h4 : monWeight W (m - Finsupp.single (.inr k) 1) + v k ≤ 0 + v k := by
            rw [h2, zero_add]; exact hvb k
          exact le_antisymm (le_of_add_le_add_right h4) (by positivity)
        have h5 : m - Finsupp.single (.inr k) 1 = 0 := by
          ext i
          have h6 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 h3 i
            (Finset.mem_univ i)
          rcases mul_eq_zero.1 h6 with h7 | h7
          · exact_mod_cast h7
          · exact absurd h7 (hW i).ne'
        refine ⟨k, ?_, ?_⟩
        · rw [h3, zero_add] at h2; exact h2
        · rw [h1, h5, zero_add]
      symm
      refine Finset.sum_bij_ne_zero (fun k _ _ => Finsupp.single (Sum.inr k) 1) ?_ ?_ ?_ ?_
      · intro k hk hne
        have hk' : v k = b := (Finset.mem_filter.1 hk).2
        have hc1 : P.coeff (Finsupp.single (Sum.inr k) 1) ≠ 0 := left_ne_zero_of_mul hne
        refine Finset.mem_filter.2
            ⟨Finset.mem_filter.2 ⟨MvPolynomial.mem_support_iff.2 hc1, ?_⟩, ?_⟩
        · have := monWeight_add_single W 0 (Sum.inr k)
          rw [zero_add] at this
          rw [this]; simp [monWeight, hWdef, hk']
        · push Not; exact ⟨k, by simp⟩
      · intro k _ _ k' _ _ hkk
        have := Finsupp.single_left_injective one_ne_zero hkk
        exact Sum.inr_injective this
      · intro m hmem hne
        obtain ⟨hm1, hm2⟩ := Finset.mem_filter.1 hmem
        obtain ⟨hm3, hm4⟩ := Finset.mem_filter.1 hm1
        obtain ⟨k, hk1, hk2⟩ := hsingle m hm4 hm2
        refine ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk1⟩, ?_, hk2.symm⟩
        subst hk2
        convert hne using 1
        simp only [linPart]
        congr 1
        rw [Finset.prod_eq_single (Sum.inr k) (by
          intro j _ hj; simp [Ne.symm hj]) (by simp)]
        simp
      · intro k _ _
        simp only [linPart]
        congr 1
        rw [Finset.prod_eq_single (Sum.inr k) (by
          intro j _ hj; simp [Ne.symm hj]) (by simp)]
        simp
    · rw [Finset.filter_filter]
      simp only [not_not]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm0 := (Finset.mem_filter.1 hm).2.2
      rw [Fintype.prod_sum_type]
      simp [hm0]
  have hκ : ∀ e ≤ b, (∑ k, tpow ℝ (v k) * (a (.inr k) * u (.inr k))).coeff e =
      if e = b then ∑ k with v k = b, linPart F₁ (.inr k) * linPart G₁ (.inr k) else 0 := by
    intro e he
    rw [AddMonoidAlgebra.coeff_sum, sum_apply]
    split_ifs with heb
    · subst heb
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with hk
      · rw [← hk, coeff_tpow_mul_self, map_mul, haa, hua]
      · exact coeff_tpow_mul_of_lt (lt_of_le_of_ne (hvb k) (Ne.symm hk)) _
    · exact Finset.sum_eq_zero fun k _ =>
        coeff_tpow_mul_of_lt ((lt_of_le_of_ne he heb).trans_le (hvb k)) _
  have hall : ∀ e ≤ b, (V - V₀).coeff e = (aeval (dil W u) F₁).coeff e
      + (aeval (dil W a) G₁).coeff e
      - (∑ k, tpow ℝ (v k) * (a (.inr k) * u (.inr k))).coeff e := by
    intro e he
    have := hrem e he
    simp only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add, sub_apply,
      add_apply] at this ⊢
    linarith
  constructor
  · intro e he
    rw [hall e he.le, hκ e he.le, ite_eq_right he.ne]
    have h1 := aeval_dil_mem (c := c) hF₁ u e (he.le.trans hbc) he
    have h2 := aeval_dil_mem (c := c) hG₁ a e (he.le.trans hbc) he
    rw [h1, h2]; ring
  · rw [hall b le_rfl, hκ b le_rfl, ite_eq_left rfl, split F₁ hF₁ u, split G₁ hG₁ a]
    simp only [hua, haa, hus, has]
    have : ∑ k with v k = b, linPart G₁ (.inr k) * linPart F₁ (.inr k)
        = ∑ k with v k = b, linPart F₁ (.inr k) * linPart G₁ (.inr k) :=
      Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [this]; ring

end ContactRigidity
