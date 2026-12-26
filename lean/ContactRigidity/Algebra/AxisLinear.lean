-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Algebra.AxisStep

/-!
# The linear change at one weight

The equation at weight `b`, evaluated at labels on the axes of weight `b` of both sides, gives a
dual pair of matrices. The linear change with these matrices names the variables of weight `b`
on the second side by those of the first side.
-/

@[expose] public section

open MvPolynomial
open scoped NNReal

namespace ContactRigidity

variable {ι σ τ : Type} [Fintype ι] [Fintype σ] [Fintype τ] {𝔭 𝔮 : Type*}
  {c b : ℝ≥0} {w : ι → ℝ≥0} {j : σ → ι} {F : 𝔭 → MvPolynomial ι ℝ}
  {G : 𝔮 → MvPolynomial ι ℝ} {ω : τ → ℝ≥0} {j' : σ → τ}
  {F' : 𝔭 → MvPolynomial τ ℝ} {G' : 𝔮 → MvPolynomial τ ℝ}

/-- The linear coefficients of weight `b` of the first family, up to polynomials in the
coefficients of smaller weight, are linear in those of the second family. -/
theorem Matches.exists_half (h : Matches c b w j F G ω j' F' G') (hb : 0 < b) (hbc : b ≤ c)
    (hQ : ∀ i, w i = b → ∃ y, OnAxis (linPart (G y)) i) :
    ∃ (A : {i // w i = b} → τ → ℝ) (U : {i // w i = b} → MvPolynomial σ ℝ),
      (∀ i t, ω t ≠ b → A i t = 0) ∧
      (∀ i m, (U i).coeff m ≠ 0 → monWeight (w ∘ j) m = b) ∧
      ∀ x i, linPart (F x) i.1 - eval (linPart (F x) ∘ j) (U i) =
        ∑ t, A i t * linPart (F' x) t := by
  classical
  choose y hy using fun i : {i // w i = b} => hQ i.1 i.2
  refine ⟨fun i t => if ω t = b then linPart (G' (y i)) t / linPart (G (y i)) i.1 else 0,
    fun i => C (linPart (G (y i)) i.1)⁻¹ *
      (cut h.inj' (w ∘ j) (· = b) (G' (y i)) - cut h.inj (w ∘ j) (· = b) (G (y i))),
    fun i t ht => ite_eq_right ht, ?_, ?_⟩
  · intro i m hm
    rw [coeff_C_mul, AddMonoidAlgebra.coeff_sub_apply] at hm
    by_contra hcon
    apply hm
    rw [coeff_cut_of_not h.inj' (P := (· = b)) _ hcon, coeff_cut_of_not h.inj (P := (· = b)) _ hcon]
    simp
  · intro x i
    have h1 := h.half hb hbc i.2 (hy i) x
    have h2 := (hy i).1
    have h3 : ∑ t, (if ω t = b then linPart (G' (y i)) t / linPart (G (y i)) i.1 else 0) *
        linPart (F' x) t = (linPart (G (y i)) i.1)⁻¹ *
          ∑ t : {t // ω t = b}, linPart (F' x) t.1 * linPart (G' (y i)) t.1 := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun t => ω t = b) (by simp)
        (fun t => linPart (F' x) t * linPart (G' (y i)) t), Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs
      · ring
      · simp
    rw [h3, map_mul, eval_C, map_sub]
    have h4 : (∑ t : {t // ω t = b}, linPart (F' x) t.1 * linPart (G' (y i)) t.1) =
        linPart (F x) i.1 * linPart (G (y i)) i.1 +
          eval (linPart (F x) ∘ j) (cut h.inj (w ∘ j) (· = b) (G (y i))) -
          eval (linPart (F x) ∘ j) (cut h.inj' (w ∘ j) (· = b) (G' (y i))) := by linarith
    rw [h4]
    field_simp
    ring

/-- The equation at weight `b` for labels whose coefficients of smaller weight vanish. -/
theorem Matches.eqn_low (h : Matches c b w j F G ω j' F' G') (hb : 0 < b) (hbc : b ≤ c) {x : 𝔭}
    {y : 𝔮} (hx : linPart (F x) ∘ j = 0) (hy : linPart (G y) ∘ j = 0) :
    (∑ i : {i // w i = b}, linPart (F x) i.1 * linPart (G y) i.1) =
      ∑ t : {t // ω t = b}, linPart (F' x) t.1 * linPart (G' y) t.1 := by
  have h1 := h.eqn hb hbc x y
  rw [hx, hy, eval_zero_of_weight hb (fun m hm => weight_cut h.inj hm),
    eval_zero_of_weight hb (fun m hm => weight_cut h.inj' hm),
    eval_zero_of_weight hb (fun m hm => weight_cut h.inj hm),
    eval_zero_of_weight hb (fun m hm => weight_cut h.inj' hm)] at h1
  simpa using h1

theorem sum_mul_onAxis {κ : Type*} [Fintype κ] {v : κ → ℝ} {i : κ} (hv : OnAxis v i)
    (f : κ → ℝ) : ∑ k, f k * v k = f i * v i := by
  classical
  rw [Finset.sum_eq_single i]
  · intro k _ hk; rw [hv.2 k hk, mul_zero]
  · simp

/-- **The linear change.** -/
theorem Matches.exists_stage (h : Matches c b w j F G ω j' F' G') (hb : 0 < b) (hbc : b ≤ c)
    (hP : ∀ i, w i = b → ∃ x, OnAxis (linPart (F x)) i)
    (hQ : ∀ i, w i = b → ∃ y, OnAxis (linPart (G y)) i)
    (hP' : ∀ t, b ≤ ω t → ∃ x, OnAxis (linPart (F' x)) t)
    (hQ' : ∀ t, b ≤ ω t → ∃ y, OnAxis (linPart (G' y)) t) :
    ∃ (τ₁ : Type) (_ : Fintype τ₁) (ω₁ : τ₁ → ℝ≥0) (j₁ : σ → τ₁) (k : {i // w i = b} → τ₁)
      (F₁ : 𝔭 → MvPolynomial τ₁ ℝ) (G₁ : 𝔮 → MvPolynomial τ₁ ℝ)
      (U V : {i // w i = b} → MvPolynomial σ ℝ),
      Stage c b w j F G ω₁ j₁ k F₁ G₁ ∧
      (∀ t, ω₁ t = b ∨ ∃ t', ω t' = ω₁ t) ∧
      (∀ i m, (U i).coeff m ≠ 0 → monWeight (w ∘ j) m = b) ∧
      (∀ i m, (V i).coeff m ≠ 0 → monWeight (w ∘ j) m = b) ∧
      (∀ x i, linPart (F₁ x) (k i) = linPart (F x) i.1 - eval (linPart (F x) ∘ j) (U i)) ∧
      (∀ y i, linPart (G₁ y) (k i) = linPart (G y) i.1 - eval (linPart (G y) ∘ j) (V i)) ∧
      (IsPolyIn F F₁ → IsPolyIn F F') := by
  classical
  obtain ⟨A, U, hA0, hU, hA⟩ := h.exists_half hb hbc hQ
  obtain ⟨D, V, hD0, hV, hD⟩ := h.swap.exists_half hb hbc hP
  -- the matrices are dual on the second side
  have hDA : ∀ t t', ω t = b → ∑ i, D i t * A i t' = if t = t' then 1 else 0 := by
    intro t t' ht
    by_cases ht' : ω t' = b
    · obtain ⟨x, hx⟩ := hP' t' ht'.ge
      obtain ⟨y, hy⟩ := hQ' t ht.ge
      have hx0 := h.low_zero' hx ht'.ge
      have hy0 := h.swap.low_zero' hy ht.ge
      have e1 : ∀ i : {i // w i = b}, linPart (F x) i.1 = A i t' * linPart (F' x) t' := by
        intro i
        have := hA x i
        rw [hx0, eval_zero_of_weight hb (hU i), sub_zero, sum_mul_onAxis hx] at this
        exact this
      have e2 : ∀ i : {i // w i = b}, linPart (G y) i.1 = D i t * linPart (G' y) t := by
        intro i
        have := hD y i
        rw [hy0, eval_zero_of_weight hb (hV i), sub_zero, sum_mul_onAxis hy] at this
        exact this
      have e3 := h.eqn_low hb hbc hx0 hy0
      simp only [e1, e2] at e3
      have e4 : ∑ i, A i t' * linPart (F' x) t' * (D i t * linPart (G' y) t) =
          (∑ i, D i t * A i t') * (linPart (F' x) t' * linPart (G' y) t) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      have e5 : ∑ s : {t // ω t = b}, linPart (F' x) s.1 * linPart (G' y) s.1 =
          (if t = t' then 1 else 0) * (linPart (F' x) t' * linPart (G' y) t) := by
        rw [Finset.sum_eq_single (⟨t, ht⟩ : {t // ω t = b})]
        · by_cases htt : t = t'
          · subst htt; rw [ite_eq_left rfl, one_mul]
          · rw [ite_eq_right htt, hx.2 t htt, zero_mul, zero_mul]
        · intro s _ hs
          rw [hy.2 s.1 fun hcon => hs (Subtype.ext hcon), mul_zero]
        · simp
      rw [e4, e5] at e3
      exact mul_right_cancel₀ (mul_ne_zero hx.1 hy.1) e3
    · rw [ite_eq_right fun hcon : t = t' => ht' (hcon ▸ ht)]
      exact Finset.sum_eq_zero fun i _ => by rw [hA0 i t' ht', mul_zero]
  -- and on the first side
  have hAD : ∀ i k, ∑ t, A i t * D k t = if i = k then 1 else 0 := by
    intro i k
    obtain ⟨x, hx⟩ := hP k.1 k.2
    have hx0 := h.low_zero hx k.2.ge
    have e1 : ∀ i : {i // w i = b}, ∑ t, A i t * linPart (F' x) t = linPart (F x) i.1 := by
      intro i
      rw [← hA x i, hx0, eval_zero_of_weight hb (hU i), sub_zero]
    have hxk : ∀ i : {i // w i = b}, i ≠ k → linPart (F x) i.1 = 0 := fun i hi =>
      hx.2 _ fun hcon => hi (Subtype.ext hcon)
    have e2 : ∀ t, ω t = b → linPart (F' x) t = D k t * linPart (F x) k.1 := by
      intro t ht
      have e3 : linPart (F' x) t = ∑ t', (∑ i, D i t * A i t') * linPart (F' x) t' := by
        simp only [hDA t _ ht]
        simp
      rw [e3]
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [mul_assoc, ← Finset.mul_sum, e1]
      rw [Finset.sum_eq_single k]
      · intro i _ hi; rw [hxk i hi, mul_zero]
      · simp
    have e4 : (∑ t, A i t * D k t) * linPart (F x) k.1 = linPart (F x) i.1 := by
      rw [← e1 i, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : ω t = b
      · rw [e2 t ht, mul_assoc]
      · rw [hA0 i t ht]; ring
    refine mul_right_cancel₀ hx.1 (e4.trans ?_)
    split_ifs with hik
    · rw [hik, one_mul]
    · rw [zero_mul, hxk i hik]
  let κ : Type := {t : τ // ω t ≠ b}
  let τ₁ : Type := {i // w i = b} ⊕ κ
  let ω₁ : τ₁ → ℝ≥0 := Sum.elim (fun _ => b) (fun u => ω u.1)
  let L : Matrix τ₁ τ ℝ := fun s t =>
    Sum.elim (fun i => A i t) (fun u : κ => if t = u.1 then 1 else 0) s
  let L' : Matrix τ τ₁ ℝ := fun t s =>
    Sum.elim (fun i => D i t) (fun u : κ => if t = u.1 then 1 else 0) s
  have hL1 : ∀ i t, L (.inl i) t = A i t := fun _ _ => rfl
  have hL2 : ∀ (u : κ) t, L (.inr u) t = if t = u.1 then 1 else 0 := fun _ _ => rfl
  have hL1' : ∀ i t, L' t (.inl i) = D i t := fun _ _ => rfl
  have hL2' : ∀ (u : κ) t, L' t (.inr u) = if t = u.1 then 1 else 0 := fun _ _ => rfl
  have hLL' : L * L' = 1 := by
    ext s s'
    rw [Matrix.mul_apply, Matrix.one_apply]
    rcases s with i | u <;> rcases s' with i' | u'
    · simp only [hL1, hL1', hAD]
      by_cases hi : i = i'
      · rw [ite_eq_left hi, ite_eq_left (congrArg Sum.inl hi)]
      · rw [ite_eq_right hi, ite_eq_right fun hcon => hi (Sum.inl_injective hcon)]
    · simp only [hL1, hL2']
      rw [Finset.sum_eq_single u'.1 (fun t _ ht => by simp [ht]) (by simp), hA0 i u'.1 u'.2]
      simp
    · simp only [hL2, hL1']
      rw [Finset.sum_eq_single u.1 (fun t _ ht => by simp [ht]) (by simp), hD0 i' u.1 u.2]
      simp
    · simp only [hL2, hL2']
      rw [Finset.sum_eq_single u.1 (fun t _ ht => by simp [ht]) (by simp), ite_eq_left rfl, one_mul]
      by_cases hu : u = u'
      · rw [ite_eq_left (congrArg Subtype.val hu), ite_eq_left (congrArg Sum.inr hu)]
      · rw [ite_eq_right fun hcon => hu (Subtype.ext hcon),
          ite_eq_right fun hcon => hu (Sum.inr_injective hcon)]
  have hL'L : L' * L = 1 := by
    ext t t'
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type]
    simp only [hL1, hL1', hL2, hL2']
    by_cases ht : ω t = b
    · rw [hDA t t' ht, Finset.sum_eq_zero (s := (Finset.univ : Finset κ)), add_zero]
      intro u _
      rw [ite_eq_right fun hcon : t = u.1 => u.2 (hcon ▸ ht), zero_mul]
    · rw [Finset.sum_eq_zero (s := (Finset.univ : Finset {i // w i = b}))
        fun i _ => by rw [hD0 i t ht, zero_mul], zero_add]
      rw [Finset.sum_eq_single (⟨t, ht⟩ : κ)]
      · simp [eq_comm]
      · intro u _ hu
        rw [ite_eq_right fun hcon => hu (Subtype.ext hcon.symm), zero_mul]
      · simp
  have hLw : ∀ s t, L s t ≠ 0 → ω₁ s = ω t := by
    intro s t hst
    rcases s with i | u
    · by_contra hcon
      exact hst (hA0 i t fun ht => hcon ht.symm)
    · by_contra hcon
      exact hst (ite_eq_right fun ht => hcon (by rw [ht]; rfl))
  have hLw' : ∀ t s, L' t s ≠ 0 → ω₁ s = ω t := by
    intro t s hst
    rcases s with i | u
    · by_contra hcon
      exact hst (hD0 i t fun ht => hcon ht.symm)
    · by_contra hcon
      exact hst (ite_eq_right fun ht => hcon (by rw [ht]; rfl))
  have hpos : ∀ s, 0 < ω₁ s := by
    intro s
    rcases s with i | u
    · exact hb
    · exact h.pos' u.1
  have hjne : ∀ s, ω (j' s) ≠ b := fun s => by rw [h.wt]; exact (h.lt s).ne
  let j₁ : σ → τ₁ := fun s => .inr ⟨j' s, hjne s⟩
  have hj₁ : Function.Injective j₁ := fun s s' hs =>
    h.inj' (congrArg Subtype.val (Sum.inr_injective hs))
  let F₁ : 𝔭 → MvPolynomial τ₁ ℝ := fun x => aeval (fun t => ∑ s, C (L s t) * X s) (F' x)
  let G₁ : 𝔮 → MvPolynomial τ₁ ℝ := fun y => aeval (fun t => ∑ s, C (L' t s) * X s) (G' y)
  have hlF : ∀ x s, linPart (F₁ x) s = ∑ t, L s t * linPart (F' x) t := fun x s =>
    linPart_linear (fun t s => L s t) (F' x) s
  have hlG : ∀ y s, linPart (G₁ y) s = ∑ t, L' t s * linPart (G' y) t := fun y s =>
    linPart_linear (fun t s => L' t s) (G' y) s
  refine ⟨τ₁, inferInstance, ω₁, j₁, Sum.inl, F₁, G₁, U, V, ?_, ?_, hU, hV, ?_, ?_, ?_⟩
  · exact {
      pos := h.pos
      inj := h.inj
      lt := h.lt
      cov := h.cov
      pos' := hpos
      inj' := hj₁
      wt := fun s => h.wt s
      cov' := by
        intro s hs
        rcases s with i | u
        · exact absurd hs (lt_irrefl b)
        · obtain ⟨s, hs⟩ := h.cov' u.1 hs
          exact ⟨s, congrArg Sum.inr (Subtype.ext hs)⟩
      stat := fun x y => (h.stat x y).trans h.pos'
        (sameStat_linear c ω h.pos' ω₁ hpos L L' hLL' hL'L hLw hLw' (F' x) (G' y))
      lowF := fun x m hm => by
        rw [← h.lowF x m hm]
        exact coeff_linear h.inj' hj₁ (fun t s => L s t) (fun t s => rfl) (F' x) m
      lowG := fun y m hm => by
        rw [← h.lowG y m hm]
        exact coeff_linear h.inj' hj₁ (fun t s => L' t s) (fun t s => rfl) (G' y) m
      zeroF' := fun x => (constantCoeff_linear _ _).trans (h.zeroF' x)
      zeroG' := fun y => (constantCoeff_linear _ _).trans (h.zeroG' y)
      kinj := Sum.inl_injective
      kwt := fun _ => rfl
      kcov := by
        intro s hs
        rcases s with i | u
        · exact ⟨i, rfl⟩
        · exact absurd hs u.2
      axisF := by
        intro s hs
        rcases s with i | u
        · exact absurd hs (lt_irrefl b)
        · obtain ⟨x, hx⟩ := hP' u.1 (le_of_lt hs)
          refine ⟨x, ?_, fun s hsu => ?_⟩
          · rw [hlF, sum_mul_onAxis hx, hL2, ite_eq_left rfl, one_mul]
            exact hx.1
          · rw [hlF, sum_mul_onAxis hx]
            rcases s with i | u'
            · rw [hL1, hA0 i u.1 u.2, zero_mul]
            · rw [hL2, ite_eq_right fun hcon => hsu (congrArg Sum.inr (Subtype.ext hcon.symm)),
                zero_mul]
      axisG := by
        intro s hs
        rcases s with i | u
        · exact absurd hs (lt_irrefl b)
        · obtain ⟨y, hy⟩ := hQ' u.1 (le_of_lt hs)
          refine ⟨y, ?_, fun s hsu => ?_⟩
          · rw [hlG, sum_mul_onAxis hy, hL2', ite_eq_left rfl, one_mul]
            exact hy.1
          · rw [hlG, sum_mul_onAxis hy]
            rcases s with i | u'
            · rw [hL1', hD0 i u.1 u.2, zero_mul]
            · rw [hL2', ite_eq_right fun hcon => hsu (congrArg Sum.inr (Subtype.ext hcon.symm)),
                zero_mul] }
  · intro s
    rcases s with i | u
    · exact .inl rfl
    · exact .inr ⟨u.1, rfl⟩
  · intro x i
    rw [hlF]
    exact (hA x i).symm
  · intro y i
    rw [hlG]
    exact (hD y i).symm
  · rintro ⟨Q, hQ⟩
    refine ⟨fun t => ∑ s, C (L' t s) * Q s, fun x t => ?_⟩
    rw [map_sum]
    simp only [map_mul, eval_C, ← hQ, hlF, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    have h1 : ∀ t', ∑ s, L' t s * L s t' = if t = t' then 1 else 0 := by
      intro t'
      rw [← Matrix.mul_apply, hL'L, Matrix.one_apply]
    simp [h1]

end ContactRigidity
