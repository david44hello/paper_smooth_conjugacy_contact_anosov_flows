-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Algebra.AxisWeight
public import ContactRigidity.Algebra.OneWeight

/-!
# The equation at one weight

The coefficient of the stationary value at one weight, for an arbitrary index type and an
injection onto the variables of smaller weight, and the equation that it gives for two pairs of
potentials with the same stationary value.
-/

@[expose] public section

open MvPolynomial
open scoped NNReal

namespace ContactRigidity

section OneSide

variable {σ τ : Type*} [Fintype σ] [Fintype τ]

theorem coeff_critValue_cut {c : ℝ≥0} {ω : τ → ℝ≥0} (hω : ∀ t, 0 < ω t) {b : ℝ≥0} (hb : 0 < b)
    (hbc : b ≤ c) {j : σ → τ} (hj : Function.Injective j) (hlt : ∀ s, ω (j s) < b)
    (hcov : ∀ t, ω t < b → ∃ s, j s = t) {F₀ G₀ : MvPolynomial σ ℝ} {F G : MvPolynomial τ ℝ}
    (hF : ∀ m, monWeight (ω ∘ j) m < b → F₀.coeff m = F.coeff (m.mapDomain j))
    (hG : ∀ m, monWeight (ω ∘ j) m < b → G₀.coeff m = G.coeff (m.mapDomain j))
    (hF₀ : ∀ m, monWeight (ω ∘ j) m = b → F₀.coeff m = 0)
    (hG₀ : ∀ m, monWeight (ω ∘ j) m = b → G₀.coeff m = 0)
    {a u : τ → TimeRing ℝ} {a₀ u₀ : σ → TimeRing ℝ}
    (h : IsCritMod c ω F G a u) (h₀ : IsCritMod c (ω ∘ j) F₀ G₀ a₀ u₀) :
    (critValue ω F G a u - critValue (ω ∘ j) F₀ G₀ a₀ u₀).coeff b =
      (∑ t with ω t = b, linPart F t * linPart G t) +
      eval (linPart G ∘ j) (cut hj (ω ∘ j) (· = b) F) +
      eval (linPart F ∘ j) (cut hj (ω ∘ j) (· = b) G) := by
  classical
  let κ : Type _ := {t : τ // t ∉ Set.range j}
  let e : σ ⊕ κ ≃ τ :=
    ((Equiv.ofInjective j hj).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range j))
  have he1 : ∀ s, e (.inl s) = j s := fun s => rfl
  have he2 : ∀ k : κ, e (.inr k) = k.1 := fun k => rfl
  have he3 : (e.symm ∘ j) = Sum.inl := by
    funext s; simp [← he1]
  have hωe : Sum.elim (ω ∘ j) (fun k : κ => ω k.1) = ω ∘ e := by
    funext x; rcases x with s | k
    · simp [he1]
    · simp [he2]
  have hsplit : ∀ (P : MvPolynomial τ ℝ) (P₀ : MvPolynomial σ ℝ), rename e.symm P =
      rename Sum.inl P₀ + rename e.symm (P - rename j P₀) := by
    intro P P₀
    rw [map_sub, rename_rename, he3]; ring
  have hAt : ∀ (P : MvPolynomial τ ℝ) (P₀ : MvPolynomial σ ℝ),
      (∀ m, monWeight (ω ∘ j) m < b → P₀.coeff m = P.coeff (m.mapDomain j)) →
      AtLeast (Sum.elim (ω ∘ j) (fun k : κ => ω k.1)) b (rename e.symm (P - rename j P₀)) := by
    intro P P₀ hP n hn
    obtain ⟨m, rfl, hm⟩ := coeff_rename_ne_zero _ _ _ hn
    rw [monWeight_mapDomain e.symm.injective, hωe]
    have : (ω ∘ e) ∘ e.symm = ω := by funext t; simp
    rw [this]
    exact atLeast_sub_cut hj hcov hP m hm
  have hlin0 : ∀ (P : MvPolynomial τ ℝ) (P₀ : MvPolynomial σ ℝ),
      (∀ m, monWeight (ω ∘ j) m < b → P₀.coeff m = P.coeff (m.mapDomain j)) →
      linPart P₀ = linPart P ∘ j := by
    intro P P₀ hP
    funext s
    have := hP (Finsupp.single s 1) (by rw [monWeight_single_one]; exact hlt s)
    rw [Finsupp.mapDomain_single] at this
    exact this
  have hlin1 : ∀ (P : MvPolynomial τ ℝ) (P₀ : MvPolynomial σ ℝ) (k : κ),
      linPart (rename e.symm (P - rename j P₀)) (.inr k) = linPart P k.1 := by
    intro P P₀ k
    have h1 : (Sum.inr k : σ ⊕ κ) = e.symm k.1 := by rw [← he2, e.symm_apply_apply]
    rw [h1, linPart_rename_apply e.symm.injective]
    have h2 := linPart_rename_of_notMem (j := j) P₀ (t := k.1) (fun s hs => k.2 ⟨s, hs⟩)
    unfold linPart at h2 ⊢
    rw [AddMonoidAlgebra.coeff_sub_apply, h2, sub_zero]
  have hev : ∀ (P : MvPolynomial τ ℝ) (P₀ : MvPolynomial σ ℝ) (z : σ → ℝ),
      (∀ m, monWeight (ω ∘ j) m = b → P₀.coeff m = 0) →
      (∑ m ∈ (rename e.symm (P - rename j P₀)).support with
          monWeight (Sum.elim (ω ∘ j) (fun k : κ => ω k.1)) m = b ∧ ∀ k, m (.inr k) = 0,
        (rename e.symm (P - rename j P₀)).coeff m * ∏ i, z i ^ m (.inl i)) =
      eval z (cut hj (ω ∘ j) (· = b) P) := by
    intro P P₀ z hP
    have hco : ∀ m : σ →₀ ℕ, monWeight (ω ∘ j) m = b →
        (rename e.symm (P - rename j P₀)).coeff (m.mapDomain Sum.inl) =
          (cut hj (ω ∘ j) (· = b) P).coeff m := by
      intro m hm
      rw [coeff_cut_of hj (P := (· = b)) P hm]
      rw [← he3, Finsupp.mapDomain_comp, coeff_rename_mapDomain _ e.symm.injective,
        AddMonoidAlgebra.coeff_sub_apply, coeff_rename_mapDomain j hj, hP m hm, sub_zero]
    have hwt : ∀ m : σ →₀ ℕ, monWeight (Sum.elim (ω ∘ j) (fun k : κ => ω k.1))
        (m.mapDomain Sum.inl) = monWeight (ω ∘ j) m := by
      intro m
      rw [monWeight_mapDomain Sum.inl_injective]; rfl
    rw [eval_eq']
    symm
    refine Finset.sum_nbij (fun m => m.mapDomain Sum.inl) ?_ ?_ ?_ ?_
    · intro m hm
      rw [MvPolynomial.mem_support_iff] at hm
      have hmb : monWeight (ω ∘ j) m = b := by
        by_contra hcon
        exact hm (coeff_cut_of_not hj (P := (· = b)) P hcon)
      rw [Finset.mem_filter, MvPolynomial.mem_support_iff, hco m hmb, hwt]
      refine ⟨hm, hmb, fun k => ?_⟩
      exact Finsupp.mapDomain_of_notMem_range _ _ (by simp)
    · intro m _ m' _ hmm
      exact Finsupp.mapDomain_injective Sum.inl_injective hmm
    · intro n hn
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, MvPolynomial.mem_support_iff] at hn
      obtain ⟨hn1, hn2, hn3⟩ := hn
      obtain ⟨m, rfl⟩ := exists_mapDomain_eq (Sum.inl_injective (α := σ) (β := κ)) (n := n)
        (fun t ht => by
          rcases t with s | k
          · exact ⟨s, rfl⟩
          · exact absurd (hn3 k) ht)
      rw [hwt] at hn2
      refine ⟨m, ?_, rfl⟩
      rw [Finset.mem_coe, MvPolynomial.mem_support_iff, ← hco m hn2]
      exact hn1
    · intro m hm
      rw [MvPolynomial.mem_support_iff] at hm
      have hmb : monWeight (ω ∘ j) m = b := by
        by_contra hcon
        exact hm (coeff_cut_of_not hj (P := (· = b)) P hcon)
      simp only [hco m hmb, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
  have hcrit := h.reindex e
  have hval := critValue_reindex e ω F G a u
  rw [← hωe, hsplit F F₀, hsplit G G₀] at hcrit hval
  have key := (coeff_critValue_eq c (ω ∘ j) (fun k : κ => ω k.1) (fun s => hω _) hb hbc hlt
    (fun k => by
      by_contra hcon
      obtain ⟨s, hs⟩ := hcov k.1 (not_le.1 hcon)
      exact k.2 ⟨s, hs⟩) F₀ G₀ _ _ (hAt F F₀ hF) (hAt G G₀ hG) hcrit h₀).2
  rw [hval] at key
  rw [key, hev F F₀ _ hF₀, hev G G₀ _ hG₀, hlin0 F F₀ hF, hlin0 G G₀ hG]
  congr 2
  simp only [hlin1]
  rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp e, Fintype.sum_sum_type]
  simp only [he1, he2, (hlt _).ne, ite_false, Finset.sum_const_zero, zero_add]

end OneSide

end ContactRigidity
