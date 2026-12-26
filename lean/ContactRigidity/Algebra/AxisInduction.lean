-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Algebra.AxisShear

/-!
# The induction over the weights

The weights of the monomials on the first side and the weights of the variables on the second
side, up to `c`, form a finite set. The induction runs through this set in increasing order. At
the end the variables of both sides are identified, and the linear coefficients of the second
family are polynomials in those of the first family.
-/

@[expose] public section

open MvPolynomial
open scoped NNReal

namespace ContactRigidity

variable {ι : Type} [Fintype ι] {𝔭 𝔮 : Type*}

omit [Fintype ι] in
theorem IsRich.comp {σ : Type} {P : 𝔭 → ι → ℝ} (hP : IsRich P) {j : σ → ι}
    (hj : Function.Injective j) : IsRich fun x => P x ∘ j := by
  classical
  obtain ⟨ε, hε, hP⟩ := hP
  refine ⟨ε, hε, fun v hv => ?_⟩
  obtain ⟨x, hx⟩ := hP (Function.extend j v 0) fun i => by
    by_cases hi : ∃ s, j s = i
    · obtain ⟨s, rfl⟩ := hi
      rw [hj.extend_apply]; exact hv s
    · rw [Function.extend_apply' _ _ _ hi]; simpa using hε
  exact ⟨x, by simp only [hx]; exact Function.extend_comp hj v 0⟩

omit [Fintype ι] in
theorem IsRich.exists_onAxis {P : 𝔭 → ι → ℝ} (hP : IsRich P) (i : ι) :
    ∃ x, OnAxis (P x) i := by
  classical
  obtain ⟨ε, hε, hP⟩ := hP
  obtain ⟨x, hx⟩ := hP (Pi.single i (ε / 2)) fun k => by
    by_cases hk : k = i
    · subst hk
      rw [Pi.single_eq_same, abs_of_pos (by linarith)]; linarith
    · rw [Pi.single_eq_of_ne hk]; simpa using hε
  refine ⟨x, ?_, fun k hk => ?_⟩
  · rw [hx, Pi.single_eq_same]; exact (half_pos hε).ne'
  · rw [hx, Pi.single_eq_of_ne hk]

/-- **The induction.** -/
theorem isPolyIn_of_matches {c : ℝ≥0} {w : ι → ℝ≥0} (F : 𝔭 → MvPolynomial ι ℝ)
    (G : 𝔮 → MvPolynomial ι ℝ) (hP : IsRich fun x => linPart (F x))
    (hQ : IsRich fun y => linPart (G y)) (S : Finset ℝ≥0) (hS0 : ∀ s ∈ S, 0 < s)
    (hSc : ∀ s ∈ S, s ≤ c)
    (hS : ∀ m : ι →₀ ℕ, monWeight w m ≤ c → monWeight w m = 0 ∨ monWeight w m ∈ S) (n : ℕ) :
    ∀ b ∈ S, (S.filter (b ≤ ·)).card = n →
      ∀ (τ : Type) (_ : Fintype τ) (ω : τ → ℝ≥0) (j' : {i // w i < b} → τ)
        (F' : 𝔭 → MvPolynomial τ ℝ) (G' : 𝔮 → MvPolynomial τ ℝ), (∀ t, ω t ∈ S) →
        Matches c b w (Subtype.val : {i // w i < b} → ι) F G ω j' F' G' →
        (∀ t, b ≤ ω t → ∃ x, OnAxis (linPart (F' x)) t) →
        (∀ t, b ≤ ω t → ∃ y, OnAxis (linPart (G' y)) t) → IsPolyIn F F' := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro b hbS hcard τ _ ω j' F' G' hωS h hP' hQ'
  have hb := hS0 b hbS
  have hbc := hSc b hbS
  obtain ⟨τ₁, _, ω₁, j₁, k, F₁, G₁, U, V, h₁, hω₁, hU, hV, hp₁, hq₁, back₁⟩ :=
    h.exists_stage hb hbc (fun i _ => hP.exists_onAxis i) (fun i _ => hQ.exists_onAxis i) hP' hQ'
  obtain ⟨F₂, G₂, h₂, hp₂, hq₂, back₂⟩ := h₁.shear hb hbc U hU
  obtain ⟨G₃, F₃, h₃, hq₃, hp₃, -⟩ := h₂.swap.shear hb hbc V hV
  have hpk : ∀ x i, linPart (F₃ x) (k i) = linPart (F x) i.1 := by
    intro x i
    rw [hp₃, hp₂, hp₁]; ring
  have hqk : ∀ y i, linPart (G₃ y) (k i) = linPart (G y) i.1 := by
    intro y i
    rw [hq₃, hq₂, hq₁]; ring
  obtain ⟨F₄, G₄, h₄, hp₄, hq₄, hcF, hcG⟩ := h₃.swap.finish hb hbc
    (hP.comp Subtype.val_injective) (hQ.comp Subtype.val_injective) hpk hqk
  refine back₁ (back₂ ?_)
  suffices hmain : IsPolyIn F F₄ by
    obtain ⟨Q, hQ⟩ := hmain
    exact ⟨Q, fun x t => by rw [← hQ, hp₄, hp₃]⟩
  have hωS₁ : ∀ t, ω₁ t ∈ S := by
    intro t
    rcases hω₁ t with ht | ⟨t', ht⟩
    · rw [ht]; exact hbS
    · rw [← ht]; exact hωS t'
  by_cases hne : (S.filter (b < ·)).Nonempty
  · -- the next element of the finite set
    let b₁ := (S.filter (b < ·)).min' hne
    have hb₁ := Finset.min'_mem _ hne
    rw [Finset.mem_filter] at hb₁
    have hmin : ∀ s ∈ S, s < b₁ → s ≤ b := by
      intro s hs hsb
      by_contra hcon
      exact absurd (Finset.min'_le _ s (Finset.mem_filter.2 ⟨hs, not_le.1 hcon⟩)) (not_le.2 hsb)
    obtain ⟨j₂, h₅⟩ := h₄.next hb₁.2 (fun m hm => by
        rcases hS m (hm.le.trans (hSc _ hb₁.1)) with h0 | h0
        · rw [h0]; exact zero_le
        · exact hmin _ h0 hm)
      (fun t ht => hmin _ (hωS₁ t) ht) (fun x i => by rw [hp₄, hpk])
      (fun y i => by rw [hq₄, hqk]) hcF hcG
    refine ih _ ?_ b₁ hb₁.1 rfl τ₁ _ ω₁ j₂ F₄ G₄ hωS₁ h₅
      (fun t ht => h₄.axisF t (hb₁.2.trans_le ht)) (fun t ht => h₄.axisG t (hb₁.2.trans_le ht))
    rw [← hcard]
    refine Finset.card_lt_card ⟨fun s hs => ?_, fun hcon => ?_⟩
    · rw [Finset.mem_filter] at hs ⊢
      exact ⟨hs.1, hb₁.2.le.trans hs.2⟩
    · have := hcon (Finset.mem_filter.2 ⟨hbS, le_refl b⟩)
      rw [Finset.mem_filter] at this
      exact absurd hb₁.2 (not_lt.2 this.2)
  · -- all variables are identified
    have hle : ∀ t, ω₁ t ≤ b := by
      intro t
      by_contra hcon
      exact hne ⟨ω₁ t, Finset.mem_filter.2 ⟨hωS₁ t, not_le.1 hcon⟩⟩
    have hex : ∀ t, ∃ i, ∀ x, linPart (F₄ x) t = linPart (F x) i := by
      intro t
      rcases (hle t).lt_or_eq with ht | ht
      · obtain ⟨s, rfl⟩ := h₄.cov' t ht
        exact ⟨s.1, fun x => congrFun (h₄.lin x) s⟩
      · obtain ⟨i, rfl⟩ := h₄.kcov t ht
        exact ⟨i.1, fun x => by rw [hp₄, hpk]⟩
    choose i hi using hex
    exact ⟨fun t => X (i t), fun x t => by rw [eval_X, hi]⟩

/-- **Equal stationary values force a polynomial axis map.** -/
theorem exists_polynomial_axis_map {ι ι' : Type} [Fintype ι] [Fintype ι'] (c : ℝ≥0)
    (w : ι → ℝ≥0) (w' : ι' → ℝ≥0) (hw : ∀ i, 0 < w i) (hw' : ∀ i, 0 < w' i)
    (hc : ∀ i, w i ≤ c) (hc' : ∀ i, w' i ≤ c) {𝔭 𝔮 : Type*}
    (F : 𝔭 → MvPolynomial ι ℝ) (G : 𝔮 → MvPolynomial ι ℝ)
    (F' : 𝔭 → MvPolynomial ι' ℝ) (G' : 𝔮 → MvPolynomial ι' ℝ)
    (hF : ∀ x, constantCoeff (F x) = 0) (hG : ∀ y, constantCoeff (G y) = 0)
    (hF' : ∀ x, constantCoeff (F' x) = 0) (hG' : ∀ y, constantCoeff (G' y) = 0)
    (hstat : ∀ x y, SameStat c w (F x) (G y) w' (F' x) (G' y))
    (hP : IsRich fun x => linPart (F x)) (hQ : IsRich fun y => linPart (G y))
    (hP' : IsRich fun x => linPart (F' x)) (hQ' : IsRich fun y => linPart (G' y)) :
    ∃ Q : ι' → MvPolynomial ι ℝ, ∀ x j, linPart (F' x) j = eval (linPart (F x)) (Q j) := by
  classical
  let S : Finset ℝ≥0 :=
    ((finite_monWeight_le hw c).toFinset.image (monWeight w)).filter (0 < ·) ∪
      Finset.univ.image w'
  have hS0 : ∀ s ∈ S, 0 < s := by
    intro s hs
    rcases Finset.mem_union.1 hs with hs | hs
    · exact (Finset.mem_filter.1 hs).2
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hs
      exact hw' t
  have hSc : ∀ s ∈ S, s ≤ c := by
    intro s hs
    rcases Finset.mem_union.1 hs with hs | hs
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hs).1
      exact (Set.Finite.mem_toFinset _).1 hm
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hs
      exact hc' t
  have hS : ∀ m : ι →₀ ℕ, monWeight w m ≤ c → monWeight w m = 0 ∨ monWeight w m ∈ S := by
    intro m hm
    rcases eq_zero_or_pos (monWeight w m) with h0 | h0
    · exact .inl h0
    · refine .inr
        (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨m, ?_, rfl⟩, h0⟩))
      exact (Set.Finite.mem_toFinset _).2 hm
  have hwS : ∀ i, w i ∈ S := by
    intro i
    have := hS (Finsupp.single i 1)
    rw [monWeight_single_one] at this
    exact (this (hc i)).resolve_left (hw i).ne'
  have hwS' : ∀ t, w' t ∈ S := fun t =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))
  rcases S.eq_empty_or_nonempty with hSe | hSn
  · exact ⟨fun t => 0, fun x t => absurd (hwS' t) (by rw [hSe]; exact Finset.notMem_empty _)⟩
  · let b := S.min' hSn
    have hbS : b ∈ S := Finset.min'_mem _ hSn
    have hmin : ∀ s ∈ S, b ≤ s := fun s hs => Finset.min'_le _ s hs
    have hemp : IsEmpty {i // w i < b} :=
      ⟨fun i => absurd (hmin _ (hwS i.1)) (not_le.2 i.2)⟩
    refine isPolyIn_of_matches F G hP hQ S hS0 hSc hS _ b hbS rfl ι' inferInstance w'
      (fun i => hemp.elim i) F' G' hwS' ?_ (fun t _ => hP'.exists_onAxis t)
      (fun t _ => hQ'.exists_onAxis t)
    have hm0 : ∀ m : {i // w i < b} →₀ ℕ, m = 0 := fun m => Subsingleton.elim _ _
    exact {
      pos := hw
      inj := Subtype.val_injective
      lt := fun i => i.2
      cov := fun i hi => ⟨⟨i, hi⟩, rfl⟩
      pos' := hw'
      inj' := fun i => hemp.elim i
      wt := fun i => hemp.elim i
      cov' := fun t ht => absurd (hmin _ (hwS' t)) (not_le.2 ht)
      stat := hstat
      lowF := fun x m _ => by
        rw [hm0 m, Finsupp.mapDomain_zero, Finsupp.mapDomain_zero]
        exact (hF' x).trans (hF x).symm
      lowG := fun y m _ => by
        rw [hm0 m, Finsupp.mapDomain_zero, Finsupp.mapDomain_zero]
        exact (hG' y).trans (hG y).symm
      zeroF' := hF'
      zeroG' := hG' }

end ContactRigidity
