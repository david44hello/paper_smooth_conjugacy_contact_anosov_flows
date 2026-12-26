-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Algebra.AxisLinear

/-!
# The nonlinear changes at one weight

A shear removes a polynomial in the coefficients of smaller weight from the linear coefficients
of weight `b`. When the linear coefficients of weight `b` agree, the terms of weight `b` of the
two families differ by the partial evaluations of one balanced polynomial, and a last
change makes them equal.
-/

@[expose] public section

open MvPolynomial
open scoped NNReal

namespace ContactRigidity

section Weights

variable {σ τ : Type*} [Fintype σ] [Fintype τ]

theorem sum_inl_eq_monWeight (ω : τ → ℝ≥0) (m : τ ⊕ τ →₀ ℕ) :
    ∑ t, (m (.inl t) : ℝ≥0) * ω t = monWeight (Sum.elim ω 0) m := by
  simp [monWeight, Fintype.sum_sum_type]

theorem sum_inr_eq_monWeight (ω : τ → ℝ≥0) (m : τ ⊕ τ →₀ ℕ) :
    ∑ t, (m (.inr t) : ℝ≥0) * ω t = monWeight (Sum.elim 0 ω) m := by
  simp [monWeight, Fintype.sum_sum_type]

/-- A balanced polynomial stays balanced under an injection of the variables. -/
theorem isBalanced_rename {j : σ → τ} (hj : Function.Injective j) {ω : τ → ℝ≥0} {b : ℝ≥0}
    {H : MvPolynomial (σ ⊕ σ) ℝ} (hH : IsBalanced (ω ∘ j) b H) :
    IsBalanced ω b (rename (Sum.map j j) H) := by
  intro m hm
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ hm
  have h1 := hH u hu
  rw [sum_inl_eq_monWeight, sum_inr_eq_monWeight] at h1 ⊢
  rw [monWeight_mapDomain (hj.sumMap hj), monWeight_mapDomain (hj.sumMap hj)]
  have e1 : (Sum.elim ω 0 : τ ⊕ τ → ℝ≥0) ∘ Sum.map j j = Sum.elim (ω ∘ j) 0 := by
    funext s; rcases s with s | s <;> rfl
  have e2 : (Sum.elim 0 ω : τ ⊕ τ → ℝ≥0) ∘ Sum.map j j = (Sum.elim 0 (ω ∘ j) : σ ⊕ σ → ℝ≥0) := by
    funext s; rcases s with s | s <;> rfl
  rwa [e1, e2]

/-- A monomial that contains a variable whose weight is at least the weight of the monomial is
this variable. -/
theorem eq_single_of_weight {ω : τ → ℝ≥0} (hω : ∀ t, 0 < ω t) {m : τ →₀ ℕ} {t : τ}
    (ht : m t ≠ 0) (h : monWeight ω m ≤ ω t) : m = Finsupp.single t 1 := by
  classical
  have hle : Finsupp.single t 1 ≤ m := by
    rw [Finsupp.single_le_iff]; exact Nat.one_le_iff_ne_zero.2 ht
  have h1 : m - Finsupp.single t 1 + Finsupp.single t 1 = m := tsub_add_cancel_of_le hle
  rw [← h1, monWeight_add_single] at h
  have h2 : monWeight ω (m - Finsupp.single t 1) = 0 := by
    have : monWeight ω (m - Finsupp.single t 1) + ω t ≤ 0 + ω t := by rwa [zero_add]
    exact le_antisymm (le_of_add_le_add_right this) zero_le
  have h3 : m - Finsupp.single t 1 = 0 := by
    ext s
    by_contra hs
    exact absurd ((hω s).trans_le (le_monWeight ω hs)) (by rw [h2]; exact lt_irrefl _)
  rw [← h1, h3, zero_add]

omit [Fintype τ] in
theorem linPart_sum_C_mul_X {β : Type*} [Fintype β] (e : β → ℝ) (k : β → τ) (t : τ)
    [DecidableEq τ] :
    linPart (∑ i, C (e i) * X (k i) : MvPolynomial τ ℝ) t = ∑ i, if k i = t then e i else 0 := by
  unfold linPart
  rw [coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_C_mul, coeff_X]
  by_cases h : k i = t
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right, mul_zero]
    intro hcon
    exact h (Finsupp.single_left_injective one_ne_zero hcon.symm)

end Weights

variable {ι σ τ : Type} [Fintype ι] [Fintype σ] [Fintype τ] {𝔭 𝔮 : Type*}
  {c b : ℝ≥0} {w : ι → ℝ≥0} {j : σ → ι} {F : 𝔭 → MvPolynomial ι ℝ}
  {G : 𝔮 → MvPolynomial ι ℝ} {ω : τ → ℝ≥0} {j' : σ → τ} {k : {i // w i = b} → τ}
  {F' : 𝔭 → MvPolynomial τ ℝ} {G' : 𝔮 → MvPolynomial τ ℝ}

/-- **The shear.** -/
theorem Stage.shear (h : Stage c b w j F G ω j' k F' G') (hb : 0 < b) (hbc : b ≤ c)
    (U : {i // w i = b} → MvPolynomial σ ℝ)
    (hU : ∀ i m, (U i).coeff m ≠ 0 → monWeight (w ∘ j) m = b) :
    ∃ (F₁ : 𝔭 → MvPolynomial τ ℝ) (G₁ : 𝔮 → MvPolynomial τ ℝ),
      Stage c b w j F G ω j' k F₁ G₁ ∧
      (∀ x i, linPart (F₁ x) (k i) = linPart (F' x) (k i) + eval (linPart (F x) ∘ j) (U i)) ∧
      (∀ y, linPart (G₁ y) = linPart (G' y)) ∧ (IsPolyIn F F₁ → IsPolyIn F F') := by
  classical
  have hinj : Function.Injective (fun s => (Sum.inl (j' s) : τ ⊕ τ)) := fun s s' hs =>
    h.inj' (Sum.inl_injective hs)
  let H : MvPolynomial (τ ⊕ τ) ℝ :=
    ∑ i, rename (fun s => (Sum.inl (j' s) : τ ⊕ τ)) (U i) * X (Sum.inr (k i))
  have hHc : ∀ m, H.coeff m ≠ 0 → ∃ i u, (U i).coeff u ≠ 0 ∧
      m = u.mapDomain (fun s => (Sum.inl (j' s) : τ ⊕ τ)) + Finsupp.single (.inr (k i)) 1 := by
    intro m hm
    rw [coeff_sum] at hm
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [coeff_mul_X'] at hi
    split_ifs at hi with hmi
    · obtain ⟨u, hu1, hu2⟩ := coeff_rename_ne_zero _ _ _ hi
      refine ⟨i, u, hu2, ?_⟩
      rw [hu1, tsub_add_cancel_of_le]
      rw [Finsupp.single_le_iff]
      exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hmi)
    · exact absurd rfl hi
  have hbal : IsBalanced ω b H := by
    intro m hm
    obtain ⟨i, u, hu, rfl⟩ := hHc m hm
    rw [sum_inl_eq_monWeight, sum_inr_eq_monWeight, monWeight_add_single, monWeight_add_single,
      monWeight_mapDomain hinj, monWeight_mapDomain hinj]
    constructor
    · have : (Sum.elim ω 0 : τ ⊕ τ → ℝ≥0) ∘ (fun s => (Sum.inl (j' s) : τ ⊕ τ)) = w ∘ j :=
        h.wt'
      rw [this, hU i u hu]
      simp
    · have : (Sum.elim 0 ω : τ ⊕ τ → ℝ≥0) ∘ (fun s => (Sum.inl (j' s) : τ ⊕ τ)) = 0 := rfl
      rw [this]
      simp [monWeight, h.kwt i]
  have hlow : ∀ m, H.coeff m ≠ 0 → ∀ t, m (.inl t) ≠ 0 → ω t < b := by
    intro m hm t ht
    obtain ⟨i, u, hu, rfl⟩ := hHc m hm
    rw [add_apply, Finsupp.single_eq_of_ne (by simp), add_zero] at ht
    obtain ⟨s, hs⟩ := Finsupp.mem_range_of_mapDomain_ne_zero ht
    rw [← Sum.inl_injective hs, h.wt]
    exact h.lt s
  obtain ⟨F₁, G₁, hM, hlF, hlG, -, -⟩ := h.toMatches.balanced hb hbc H hbal hlow
  have hev : ∀ x, evalFst H (linPart (F' x)) =
      ∑ i, C (eval (linPart (F x) ∘ j) (U i)) * X (k i) := by
    intro x
    simp only [H, evalFst, map_sum, map_mul, aeval_X, Sum.elim_inr, aeval_rename]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← h.lin]
    congr 1
    exact aeval_C_eq (linPart (F' x) ∘ j') (U i)
  have hlF' : ∀ x t, linPart (F₁ x) t = linPart (F' x) t +
      ∑ i, if k i = t then eval (linPart (F x) ∘ j) (U i) else 0 := by
    intro x t
    rw [hlF, hev, linPart_sum_C_mul_X]
  refine ⟨F₁, G₁, ?_, ?_, hlG, ?_⟩
  · exact {
      toMatches := hM
      kinj := h.kinj
      kwt := h.kwt
      kcov := h.kcov
      axisF := by
        intro t ht
        obtain ⟨x, hx⟩ := h.axisF t ht
        refine ⟨x, ?_⟩
        have h0 : linPart (F₁ x) = linPart (F' x) := by
          funext t'
          rw [hlF', h.low_zero' hx ht.le]
          rw [Finset.sum_eq_zero, add_zero]
          intro i _
          rw [eval_zero_of_weight hb (hU i), ite_self]
        rwa [h0]
      axisG := by
        intro t ht
        obtain ⟨y, hy⟩ := h.axisG t ht
        exact ⟨y, by rwa [hlG]⟩ }
  · intro x i
    rw [hlF', Finset.sum_eq_single i]
    · rw [ite_eq_left rfl]
    · intro i' _ hi'
      exact ite_eq_right fun hcon => hi' (h.kinj hcon)
    · simp
  · rintro ⟨Q, hQ⟩
    refine ⟨fun t => Q t - ∑ i, if k i = t then rename j (U i) else 0, fun x t => ?_⟩
    rw [map_sub, ← hQ, hlF', map_sum]
    simp only [apply_ite (eval (linPart (F x))), eval_rename, map_zero]
    ring

/-- **The last change.** When the linear coefficients of weight `b` agree, the terms of weight `b`
become equal. -/
theorem Stage.finish (h : Stage c b w j F G ω j' k F' G') (hb : 0 < b) (hbc : b ≤ c)
    (hP : IsRich fun x => linPart (F x) ∘ j) (hQ : IsRich fun y => linPart (G y) ∘ j)
    (hpk : ∀ x i, linPart (F' x) (k i) = linPart (F x) i.1)
    (hqk : ∀ y i, linPart (G' y) (k i) = linPart (G y) i.1) :
    ∃ (F₁ : 𝔭 → MvPolynomial τ ℝ) (G₁ : 𝔮 → MvPolynomial τ ℝ),
      Stage c b w j F G ω j' k F₁ G₁ ∧
      (∀ x, linPart (F₁ x) = linPart (F' x)) ∧ (∀ y, linPart (G₁ y) = linPart (G' y)) ∧
      (∀ x m, monWeight (w ∘ j) m = b →
        (F₁ x).coeff (m.mapDomain j') = (F x).coeff (m.mapDomain j)) ∧
      (∀ y m, monWeight (w ∘ j) m = b →
        (G₁ y).coeff (m.mapDomain j') = (G y).coeff (m.mapDomain j)) := by
  classical
  let f : 𝔭 → MvPolynomial σ ℝ := fun x =>
    cut h.inj (w ∘ j) (· = b) (F x) - cut h.inj' (w ∘ j) (· = b) (F' x)
  let g : 𝔮 → MvPolynomial σ ℝ := fun y =>
    cut h.inj' (w ∘ j) (· = b) (G' y) - cut h.inj (w ∘ j) (· = b) (G y)
  have hfc : ∀ x m, monWeight (w ∘ j) m = b →
      (f x).coeff m = (F x).coeff (m.mapDomain j) - (F' x).coeff (m.mapDomain j') := by
    intro x m hm
    simp only [f]
    rw [AddMonoidAlgebra.coeff_sub_apply, coeff_cut_of h.inj (P := (· = b)) _ hm,
      coeff_cut_of h.inj' (P := (· = b)) _ hm]
  have hgc : ∀ y m, monWeight (w ∘ j) m = b →
      (g y).coeff m = (G' y).coeff (m.mapDomain j') - (G y).coeff (m.mapDomain j) := by
    intro y m hm
    simp only [g]
    rw [AddMonoidAlgebra.coeff_sub_apply, coeff_cut_of h.inj (P := (· = b)) _ hm,
      coeff_cut_of h.inj' (P := (· = b)) _ hm]
  have hf : ∀ x m, (f x).coeff m ≠ 0 → monWeight (w ∘ j) m = b := by
    intro x m hm
    by_contra hcon
    apply hm
    simp only [f]
    rw [AddMonoidAlgebra.coeff_sub_apply, coeff_cut_of_not h.inj (P := (· = b)) _ hcon,
      coeff_cut_of_not h.inj' (P := (· = b)) _ hcon, sub_zero]
  have hg : ∀ y m, (g y).coeff m ≠ 0 → monWeight (w ∘ j) m = b := by
    intro y m hm
    by_contra hcon
    apply hm
    simp only [g]
    rw [AddMonoidAlgebra.coeff_sub_apply, coeff_cut_of_not h.inj (P := (· = b)) _ hcon,
      coeff_cut_of_not h.inj' (P := (· = b)) _ hcon, sub_zero]
  have hfg : ∀ x y, eval (linPart (G y) ∘ j) (f x) = eval (linPart (F x) ∘ j) (g y) := by
    intro x y
    have h1 := h.eqn hb hbc x y
    have h2 : (∑ i : {i // w i = b}, linPart (F x) i.1 * linPart (G y) i.1) =
        ∑ t : {t // ω t = b}, linPart (F' x) t.1 * linPart (G' y) t.1 := by
      refine Fintype.sum_bijective (fun i => (⟨k i, h.kwt i⟩ : {t // ω t = b})) ⟨?_, ?_⟩ _ _ ?_
      · intro i i' hi
        exact h.kinj (congrArg Subtype.val hi)
      · rintro ⟨t, ht⟩
        obtain ⟨i, hi⟩ := h.kcov t ht
        exact ⟨i, Subtype.ext hi⟩
      · intro i
        rw [hpk, hqk]
    simp only [f, g, map_sub]
    linarith
  obtain ⟨H₀, hH₀, hfst, hsnd⟩ := exists_balanced_of_eval_eq (ω := w ∘ j) (fun s => h.pos _) b
    hP hQ f g hf hg hfg
  have hbal : IsBalanced ω b (rename (Sum.map j' j') H₀) :=
    isBalanced_rename h.inj' (by rw [h.wt']; exact hH₀)
  have hlow : ∀ m, (rename (Sum.map j' j') H₀).coeff m ≠ 0 → ∀ t, m (.inl t) ≠ 0 → ω t < b := by
    intro m hm t ht
    obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ hm
    obtain ⟨s, hs⟩ := Finsupp.mem_range_of_mapDomain_ne_zero ht
    rcases s with s | s
    · rw [← Sum.inl_injective hs, h.wt]
      exact h.lt s
    · simp at hs
  obtain ⟨F₁, G₁, hM, hlF, hlG, hcF, hcG⟩ := h.toMatches.balanced hb hbc _ hbal hlow
  have hev : ∀ x, evalFst (rename (Sum.map j' j') H₀) (linPart (F' x)) = rename j' (f x) := by
    intro x
    rw [evalFst_rename, h.lin, hfst]
  have hev' : ∀ y, evalSnd (rename (Sum.map j' j') H₀) (linPart (G' y)) = rename j' (g y) := by
    intro y
    rw [evalSnd_rename, h.swap.lin, hsnd]
  have hlF' : ∀ x, linPart (F₁ x) = linPart (F' x) := by
    intro x
    funext t
    rw [hlF, hev]
    have : linPart (rename j' (f x)) t = 0 := by
      by_cases ht : ∃ s, j' s = t
      · obtain ⟨s, rfl⟩ := ht
        rw [linPart_rename_apply h.inj']
        by_contra hcon
        have := hf x _ hcon
        rw [monWeight_single_one] at this
        exact (h.lt s).ne this
      · exact linPart_rename_of_notMem _ fun s hs => ht ⟨s, hs⟩
    rw [this, add_zero]
  have hwt : ∀ m, monWeight (w ∘ j) m = b → monWeight ω (m.mapDomain j') = b := by
    intro m hm
    rw [monWeight_mapDomain h.inj', h.wt', hm]
  refine ⟨F₁, G₁, ?_, hlF', hlG, ?_, ?_⟩
  · exact {
      toMatches := hM
      kinj := h.kinj
      kwt := h.kwt
      kcov := h.kcov
      axisF := fun t ht => by
        obtain ⟨x, hx⟩ := h.axisF t ht
        exact ⟨x, by rwa [hlF']⟩
      axisG := fun t ht => by
        obtain ⟨y, hy⟩ := h.axisG t ht
        exact ⟨y, by rwa [hlG]⟩ }
  · intro x m hm
    rw [hcF x _ (hwt m hm), hev, coeff_rename_mapDomain j' h.inj', hfc x m hm]
    ring
  · intro y m hm
    rw [hcG y _ (hwt m hm), hev', coeff_rename_mapDomain j' h.inj', hgc y m hm]
    ring

/-- **The next weight.** If no monomial has a weight strictly between `b` and `b₁`, then the
families that agree through weight `b` agree below `b₁`. -/
theorem Stage.next (h : Stage c b w j F G ω j' k F' G') {b₁ : ℝ≥0} (hbb : b < b₁)
    (hgap : ∀ m : ι →₀ ℕ, monWeight w m < b₁ → monWeight w m ≤ b)
    (hgap' : ∀ t, ω t < b₁ → ω t ≤ b)
    (hpk : ∀ x i, linPart (F' x) (k i) = linPart (F x) i.1)
    (hqk : ∀ y i, linPart (G' y) (k i) = linPart (G y) i.1)
    (hcF : ∀ x m, monWeight (w ∘ j) m = b →
      (F' x).coeff (m.mapDomain j') = (F x).coeff (m.mapDomain j))
    (hcG : ∀ y m, monWeight (w ∘ j) m = b →
      (G' y).coeff (m.mapDomain j') = (G y).coeff (m.mapDomain j)) :
    ∃ j₁ : {i // w i < b₁} → τ,
      Matches c b₁ w (Subtype.val : {i // w i < b₁} → ι) F G ω j₁ F' G' := by
  classical
  have hle : ∀ i, w i < b₁ → w i ≤ b := fun i hi => by
    have := hgap (Finsupp.single i 1)
    rw [monWeight_single_one] at this
    exact this hi
  have hex : ∀ i : {i // w i < b₁}, ∃ t,
      (∃ hi : w i.1 = b, t = k ⟨i.1, hi⟩) ∨ ∃ s, j s = i.1 ∧ t = j' s := by
    rintro ⟨i, hi⟩
    rcases (hle i hi).lt_or_eq with h1 | h1
    · obtain ⟨s, hs⟩ := h.cov i h1
      exact ⟨j' s, .inr ⟨s, hs, rfl⟩⟩
    · exact ⟨k ⟨i, h1⟩, .inl ⟨h1, rfl⟩⟩
  choose j₁ hj₁ using hex
  have hwt : ∀ i, ω (j₁ i) = w i.1 := by
    intro i
    rcases hj₁ i with ⟨hi, ht⟩ | ⟨s, hs, ht⟩
    · rw [ht, h.kwt, hi]
    · rw [ht, h.wt, hs]
  have hinj : Function.Injective j₁ := by
    intro i i' hii
    have hw : w i.1 = w i'.1 := by rw [← hwt, ← hwt, hii]
    apply Subtype.ext
    rcases hj₁ i with ⟨hi, ht⟩ | ⟨s, hs, ht⟩ <;> rcases hj₁ i' with ⟨hi', ht'⟩ | ⟨s', hs', ht'⟩
    · rw [ht, ht'] at hii
      exact congrArg (fun z : {i // w i = b} => z.1) (h.kinj hii)
    · exact absurd (h.lt s') (by rw [hs', ← hw, hi]; exact lt_irrefl _)
    · exact absurd (h.lt s) (by rw [hs, hw, hi']; exact lt_irrefl _)
    · rw [ht, ht'] at hii
      rw [← hs, ← hs', h.inj' hii]
  let r : σ → {i // w i < b₁} := fun s => ⟨j s, (h.lt s).trans hbb⟩
  have hr : Function.Injective r := fun s s' hs => h.inj (congrArg Subtype.val hs)
  have hr1 : (Subtype.val : {i // w i < b₁} → ι) ∘ r = j := rfl
  have hr2 : j₁ ∘ r = j' := by
    funext s
    rcases hj₁ (r s) with ⟨hi, ht⟩ | ⟨s', hs', ht⟩
    · exact absurd (h.lt s) (by rw [show w (j s) = b from hi]; exact lt_irrefl _)
    · exact ht.trans (congrArg j' (h.inj hs'))
  have key : ∀ (P : MvPolynomial ι ℝ) (P' : MvPolynomial τ ℝ),
      (∀ m, monWeight (w ∘ j) m ≤ b → P'.coeff (m.mapDomain j') = P.coeff (m.mapDomain j)) →
      (∀ i, linPart P' (k i) = linPart P i.1) →
      ∀ m, monWeight (w ∘ (Subtype.val : {i // w i < b₁} → ι)) m < b₁ →
        P'.coeff (m.mapDomain j₁) = P.coeff (m.mapDomain Subtype.val) := by
    intro P P' h1 h2 m hm
    have hm' : monWeight (w ∘ (Subtype.val : {i // w i < b₁} → ι)) m ≤ b := by
      rw [← monWeight_mapDomain Subtype.val_injective] at hm ⊢
      exact hgap _ hm
    by_cases hall : ∃ i, m i ≠ 0 ∧ w i.1 = b
    · obtain ⟨i, hi, hib⟩ := hall
      have hms := eq_single_of_weight (ω := w ∘ (Subtype.val : {i // w i < b₁} → ι))
        (fun i => h.pos _) hi (hm'.trans hib.ge)
      rw [hms, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
      rcases hj₁ i with ⟨hi, ht⟩ | ⟨s, hs, ht⟩
      · rw [ht]; exact h2 _
      · exact absurd (h.lt s) (by rw [hs, hib]; exact lt_irrefl _)
    · obtain ⟨u, rfl⟩ := exists_mapDomain_eq hr (n := m) fun i hi => by
        have hib : w i.1 < b := lt_of_le_of_ne (hle i.1 i.2) fun hcon => hall ⟨i, hi, hcon⟩
        obtain ⟨s, hs⟩ := h.cov i.1 hib
        exact ⟨s, Subtype.ext hs⟩
      rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp, hr1, hr2]
      apply h1
      rwa [monWeight_mapDomain hr] at hm'
  refine ⟨j₁, ?_⟩
  exact {
    pos := h.pos
    inj := Subtype.val_injective
    lt := fun i => i.2
    cov := fun i hi => ⟨⟨i, hi⟩, rfl⟩
    pos' := h.pos'
    inj' := hinj
    wt := hwt
    cov' := by
      intro t ht
      rcases (hgap' t ht).lt_or_eq with h1 | h1
      · obtain ⟨s, hs⟩ := h.cov' t h1
        exact ⟨r s, (congrFun hr2 s).trans hs⟩
      · obtain ⟨i, hi⟩ := h.kcov t h1
        refine ⟨⟨i.1, i.2.trans_lt hbb⟩, ?_⟩
        rcases hj₁ ⟨i.1, i.2.trans_lt hbb⟩ with ⟨hi', ht'⟩ | ⟨s, hs, ht'⟩
        · exact ht'.trans hi
        · exact absurd (h.lt s) (by rw [hs]; exact not_lt.2 i.2.ge)
    stat := h.stat
    lowF := fun x => key (F x) (F' x) (fun m hm => by
      rcases hm.lt_or_eq with h1 | h1
      · exact h.lowF x m h1
      · exact hcF x m h1) (hpk x)
    lowG := fun y => key (G y) (G' y) (fun m hm => by
      rcases hm.lt_or_eq with h1 | h1
      · exact h.lowG y m h1
      · exact hcG y m h1) (hqk y)
    zeroF' := h.zeroF'
    zeroG' := h.zeroG' }

end ContactRigidity
