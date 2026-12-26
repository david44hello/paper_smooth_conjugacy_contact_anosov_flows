-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Algebra.Filtration
public import ContactRigidity.Algebra.AxisMap

/-!
# Weights of monomials, parts of a polynomial, and the comparison at one weight

The variables of weight below `b` on both sides are identified by two injections of one index type.
If the potentials of both sides agree below weight `b`, then the equality of the stationary values
gives one equation between the linear coefficients of weight `b` and the terms of weight `b` in
the variables of smaller weight.
-/

@[expose] public section

open MvPolynomial
open scoped NNReal

namespace ContactRigidity

section Weights

variable {σ τ : Type*} [Fintype σ] [Fintype τ]

theorem monWeight_mapDomain {j : σ → τ} (hj : Function.Injective j) (ω : τ → ℝ≥0) (m : σ →₀ ℕ) :
    monWeight ω (m.mapDomain j) = monWeight (ω ∘ j) m := by
  classical
  unfold monWeight
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image j))]
  · rw [Finset.sum_image (fun a _ b _ h => hj h)]
    simp [Finsupp.mapDomain_apply_of_injective hj]
  · intro t _ ht
    rw [Finsupp.mapDomain_of_notMem_range]
    · simp
    · intro hcon
      obtain ⟨s, hs⟩ := hcon
      exact ht (Finset.mem_image.2 ⟨s, Finset.mem_univ s, hs⟩)

theorem monWeight_single_one (ω : τ → ℝ≥0) (t : τ) : monWeight ω (Finsupp.single t 1) = ω t := by
  classical
  unfold monWeight
  rw [Finset.sum_eq_single t]
  · simp
  · intro s _ hs; simp [Ne.symm hs]
  · simp

theorem monWeight_of_zero (ω : τ → ℝ≥0) : monWeight ω 0 = 0 := by simp [monWeight]

theorem le_monWeight (ω : τ → ℝ≥0) {m : τ →₀ ℕ} {t : τ} (h : m t ≠ 0) : ω t ≤ monWeight ω m := by
  unfold monWeight
  calc ω t = 1 * ω t := (one_mul _).symm
    _ ≤ (m t : ℝ≥0) * ω t := by
        gcongr; exact_mod_cast Nat.one_le_iff_ne_zero.2 h
    _ ≤ _ := Finset.single_le_sum (f := fun i => (m i : ℝ≥0) * ω i) (fun _ _ => zero_le)
        (Finset.mem_univ t)

/-- There are only finitely many monomials of bounded weight. -/
theorem finite_monWeight_le {ω : τ → ℝ≥0} (hω : ∀ t, 0 < ω t) (c : ℝ≥0) :
    {m : τ →₀ ℕ | monWeight ω m ≤ c}.Finite := by
  classical
  refine (Set.finite_Icc 0 (Finsupp.equivFunOnFinite.symm fun t => ⌈c / ω t⌉₊)).subset ?_
  intro m hm
  refine ⟨zero_le, fun t => ?_⟩
  rw [Finsupp.equivFunOnFinite_symm_apply_apply]
  have h1 : (m t : ℝ≥0) * ω t ≤ c :=
    (Finset.single_le_sum (f := fun i => (m i : ℝ≥0) * ω i) (fun _ _ => zero_le)
      (Finset.mem_univ t)).trans hm
  have h2 : (m t : ℝ≥0) ≤ c / ω t := (le_div_iff₀ (hω t)).2 h1
  exact_mod_cast h2.trans (Nat.le_ceil _)

omit [Fintype σ] [Fintype τ] in
/-- A monomial in which only variables `j s` occur comes from a monomial in the variables `s`. -/
theorem exists_mapDomain_eq {j : σ → τ} (hj : Function.Injective j) {n : τ →₀ ℕ}
    (h : ∀ t, n t ≠ 0 → ∃ s, j s = t) : ∃ m : σ →₀ ℕ, m.mapDomain j = n :=
  ⟨n.comapDomain j hj.injOn, Finsupp.mapDomain_comapDomain j hj n fun t ht =>
    h t (Finsupp.mem_support_iff.1 ht)⟩

/-- If all variables that occur have weight below `b` and the weight is `b > 0`, then the degree
is at least two. -/
theorem two_le_sum_of_weight {ω : τ → ℝ≥0} {b : ℝ≥0} (hb : 0 < b) (n : τ → ℕ)
    (h : ∑ t, (n t : ℝ≥0) * ω t = b) (hlt : ∀ t, n t ≠ 0 → ω t < b) : 2 ≤ ∑ t, n t := by
  classical
  by_contra hcon
  have hle : ∑ t, n t ≤ 1 := by omega
  by_cases h0 : ∀ t, n t = 0
  · simp [h0] at h
    exact hb.ne h
  · push Not at h0
    obtain ⟨t, ht⟩ := h0
    have hrest : ∀ s, s ≠ t → n s = 0 := by
      intro s hs
      have h2 : ∑ x ∈ ({t, s} : Finset τ), n x ≤ ∑ x, n x :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      rw [Finset.sum_pair (Ne.symm hs)] at h2
      omega
    have h1 : n t = 1 := by
      have h2 := Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
      omega
    rw [Finset.sum_eq_single t (fun s _ hs => by simp [hrest s hs]) (by simp), h1] at h
    simp only [Nat.cast_one, one_mul] at h
    exact absurd (hlt t ht) (by rw [h]; exact lt_irrefl _)

end Weights

section Cut

variable {σ τ : Type*} [Fintype σ] [Fintype τ]

open Classical in
/-- The part of a polynomial that consists of the monomials in the variables `j s` whose weight
has the property `P`, written in the variables `s`. -/
noncomputable def cut {j : σ → τ} (hj : Function.Injective j) (ω : σ → ℝ≥0) (P : ℝ≥0 → Prop)
    (F : MvPolynomial τ ℝ) : MvPolynomial σ ℝ :=
  ∑ m ∈ (killCompl hj F).support with P (monWeight ω m), monomial m (F.coeff (m.mapDomain j))

open Classical in
omit [Fintype τ] in
theorem coeff_cut {j : σ → τ} (hj : Function.Injective j) (ω : σ → ℝ≥0) (P : ℝ≥0 → Prop)
    (F : MvPolynomial τ ℝ) (m : σ →₀ ℕ) :
    (cut hj ω P F).coeff m = if P (monWeight ω m) then F.coeff (m.mapDomain j) else 0 := by
  rw [cut, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq _ m]
  simp only [Finset.mem_filter, MvPolynomial.mem_support_iff, coeff_killCompl]
  by_cases h1 : P (monWeight ω m)
  · by_cases h2 : F.coeff (m.mapDomain j) = 0
    · simp [h2]
    · simp [h1, h2]
  · simp [h1]

theorem coeff_cut_of {j : σ → τ} (hj : Function.Injective j) {ω : σ → ℝ≥0} {P : ℝ≥0 → Prop}
    (F : MvPolynomial τ ℝ) {m : σ →₀ ℕ} (h : P (monWeight ω m)) :
    (cut hj ω P F).coeff m = F.coeff (m.mapDomain j) := by
  classical rw [coeff_cut, ite_eq_left h]

theorem coeff_cut_of_not {j : σ → τ} (hj : Function.Injective j) {ω : σ → ℝ≥0} {P : ℝ≥0 → Prop}
    (F : MvPolynomial τ ℝ) {m : σ →₀ ℕ} (h : ¬ P (monWeight ω m)) :
    (cut hj ω P F).coeff m = 0 := by
  classical rw [coeff_cut, ite_eq_right h]

theorem eval_zero_of_weight {ω : σ → ℝ≥0} {b : ℝ≥0} (hb : 0 < b) {f : MvPolynomial σ ℝ}
    (hf : ∀ m, f.coeff m ≠ 0 → monWeight ω m = b) : eval (0 : σ → ℝ) f = 0 := by
  rw [show (0 : σ → ℝ) = fun _ => (0 : ℝ) from rfl]
  have : eval (fun _ => (0 : ℝ)) f = constantCoeff f := by simp
  rw [this, constantCoeff_eq]
  by_contra hcon
  have := hf 0 hcon
  rw [monWeight_of_zero] at this
  exact hb.ne this

/-- The difference between a polynomial and its part below `b` in the variables of weight
below `b` has weight at least `b`. -/
theorem atLeast_sub_cut {j : σ → τ} (hj : Function.Injective j) {ω : τ → ℝ≥0} {b : ℝ≥0}
    (hcov : ∀ t, ω t < b → ∃ s, j s = t) {F : MvPolynomial τ ℝ} {F₀ : MvPolynomial σ ℝ}
    (h : ∀ m, monWeight (ω ∘ j) m < b → F₀.coeff m = F.coeff (m.mapDomain j)) :
    AtLeast ω b (F - rename j F₀) := by
  intro n hn
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨m, rfl⟩ := exists_mapDomain_eq hj (n := n) fun t ht =>
    hcov t ((le_monWeight ω ht).trans_lt hlt)
  rw [monWeight_mapDomain hj] at hlt
  apply hn
  rw [AddMonoidAlgebra.coeff_sub_apply, coeff_rename_mapDomain j hj, h m hlt, sub_self]

end Cut

section Reindex

variable {σ τ : Type*} [Fintype σ] [Fintype τ]

omit [Fintype σ] [Fintype τ] in
theorem dil_comp_equiv (e : σ ≃ τ) (ω : τ → ℝ≥0) (x : τ → TimeRing ℝ) :
    dil (ω ∘ e) (x ∘ e) ∘ e.symm = dil ω x := by
  funext t; simp [dil]

theorem IsCritMod.reindex (e : σ ≃ τ) {c : ℝ≥0} {ω : τ → ℝ≥0} {F G : MvPolynomial τ ℝ}
    {a u : τ → TimeRing ℝ} (h : IsCritMod c ω F G a u) :
    IsCritMod c (ω ∘ e) (rename e.symm F) (rename e.symm G) (a ∘ e) (u ∘ e) := by
  constructor
  · intro s
    have h1 := h.left (e s)
    have h2 := pderiv_rename e.symm.injective (e s) F
    rw [e.symm_apply_apply] at h2
    rwa [h2, aeval_rename, dil_comp_equiv]
  · intro s
    have h1 := h.right (e s)
    have h2 := pderiv_rename e.symm.injective (e s) G
    rw [e.symm_apply_apply] at h2
    rwa [h2, aeval_rename, dil_comp_equiv]

theorem critValue_reindex (e : σ ≃ τ) (ω : τ → ℝ≥0) (F G : MvPolynomial τ ℝ)
    (a u : τ → TimeRing ℝ) :
    critValue (ω ∘ e) (rename e.symm F) (rename e.symm G) (a ∘ e) (u ∘ e) =
      critValue ω F G a u := by
  simp only [critValue, aeval_rename, dil_comp_equiv]
  congr 1
  exact Equiv.sum_comp e fun t => tpow ℝ (ω t) * a t * u t

omit [Fintype σ] [Fintype τ] in
theorem linPart_rename_apply {j : σ → τ} (hj : Function.Injective j) (F : MvPolynomial σ ℝ)
    (s : σ) : linPart (rename j F) (j s) = linPart F s := by
  unfold linPart
  rw [← Finsupp.mapDomain_single, coeff_rename_mapDomain j hj]

omit [Fintype σ] [Fintype τ] in
theorem linPart_rename_of_notMem {j : σ → τ} (F : MvPolynomial σ ℝ) {t : τ}
    (ht : ∀ s, j s ≠ t) : linPart (rename j F) t = 0 := by
  classical
  unfold linPart
  apply coeff_rename_eq_zero
  intro u hu
  exfalso
  have h1 := Finsupp.mapDomain_of_notMem_range (f := j) u t (fun ⟨s, hs⟩ => ht s hs)
  rw [hu] at h1
  simp at h1

end Reindex

end ContactRigidity
