-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Algebra.BalancedLinAux

/-!
# Balanced changes of coordinates, with their effect on the linear coefficients

The new potentials are given by exact formulas in terms of approximate solutions of the critical
equations of the generating function. The approximate solutions are polynomials, and the
equations hold up to monomials of weight larger than `c`.
-/

@[expose] public section

open MvPolynomial
open scoped NNReal

namespace ContactRigidity

namespace BalancedLin

variable {ι : Type*} [Fintype ι]

/-- The derivative of `H` in the variable `i` of the first group, at `(x, y)`. -/
noncomputable def dFst {A : Type*} [CommRing A] [Algebra ℝ A] (H : MvPolynomial (ι ⊕ ι) ℝ)
    (x y : ι → A) (i : ι) : A := aeval (Sum.elim x y) (pderiv (.inl i) H)

/-- The derivative of `H` in the variable `i` of the second group, at `(x, y)`. -/
noncomputable def dSnd {A : Type*} [CommRing A] [Algebra ℝ A] (H : MvPolynomial (ι ⊕ ι) ℝ)
    (x y : ι → A) (i : ι) : A := aeval (Sum.elim x y) (pderiv (.inr i) H)

/-- The new first potential. -/
noncomputable def newFst (H : MvPolynomial (ι ⊕ ι) ℝ) (F : MvPolynomial ι ℝ)
    (σ : ι → MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  aeval (fun k => X k + dFst H σ X k) F - ∑ k, σ k * dFst H σ X k + aeval (Sum.elim σ X) H

/-- The new second potential. -/
noncomputable def newSnd (H : MvPolynomial (ι ⊕ ι) ℝ) (G : MvPolynomial ι ℝ)
    (s u : ι → MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  aeval s G + ∑ k, (X k - s k) * u k - aeval (Sum.elim s u) H

/-- `σ` solves the equation of the new first potential up to weights larger than `c`. -/
def SolFst (w : ι → ℝ≥0) (c : ℝ≥0) (H : MvPolynomial (ι ⊕ ι) ℝ) (F : MvPolynomial ι ℝ)
    (σ : ι → MvPolynomial ι ℝ) : Prop :=
  ∀ i, σ i - aeval (fun k => X k + dFst H σ X k) (pderiv i F) ∈ topIdeal w c

/-- `(s, u)` solves the equations of the new second potential up to weights larger than `c`. -/
structure SolSnd (w : ι → ℝ≥0) (c : ℝ≥0) (H : MvPolynomial (ι ⊕ ι) ℝ) (G : MvPolynomial ι ℝ)
    (s u : ι → MvPolynomial ι ℝ) : Prop where
  low : ∀ i, s i ∈ lowIdeal w (w i)
  fst : ∀ i, s i - (X i - dSnd H s u i) ∈ topIdeal w c
  snd : ∀ i, u i - (aeval s (pderiv i G) - dFst H s u i) ∈ topIdeal w c

variable {w : ι → ℝ≥0} {b c : ℝ≥0} {H : MvPolynomial (ι ⊕ ι) ℝ}

/-! ### Existence of the approximate solutions -/

theorem le_of_sum_eq {m₀ : ℝ≥0} (hm : ∀ i, m₀ ≤ w i) {e : ℝ≥0} (he : 0 < e) (n : ι → ℕ)
    (h : ∑ i, (n i : ℝ≥0) * w i = e) : m₀ ≤ e := by
  obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    simp [hcon] at h
    exact he.ne h
  rw [← h]
  calc m₀ ≤ w i := hm i
    _ = 1 * w i := (one_mul _).symm
    _ ≤ (n i : ℝ≥0) * w i := by
        gcongr; exact_mod_cast Nat.one_le_iff_ne_zero.2 hi
    _ ≤ _ := Finset.single_le_sum (f := fun i => (n i : ℝ≥0) * w i) (fun _ _ => zero_le)
        (Finset.mem_univ i)

theorem exists_solFst (hw : ∀ i, 0 < w i) (hb : 0 < b) (hH : IsBalanced w b H)
    (hdeg : ∀ m, H.coeff m ≠ 0 → 2 ≤ ∑ i, m (.inl i)) (c : ℝ≥0) (F : MvPolynomial ι ℝ) :
    ∃ σ, SolFst w c H F σ := by
  obtain ⟨m₀, hm₀, hm⟩ := exists_pos_le_weights w hw
  let K := lowIdeal w m₀
  let T : (ι → MvPolynomial ι ℝ) → ι → MvPolynomial ι ℝ := fun σ i =>
    aeval (fun k => X k + dFst H σ X k) (pderiv i F)
  have hstep : ∀ (n : ℕ) (σ σ' : ι → MvPolynomial ι ℝ), (∀ i, σ i - σ' i ∈ K ^ n) →
      ∀ i, T σ i - T σ' i ∈ K ^ (n + 1) := by
    intro n σ σ' h i
    refine aeval_sub_mem _ (fun k => ?_) _
    rw [add_sub_add_left_eq_sub, pow_succ]
    refine aeval_fst_sub_mem (K ^ n) K h fun m hmc => ?_
    have h1 := (coeff_pderiv_inl hH hdeg k hmc).2.1
    have h2 := prod_pow_mem_lowIdeal (w := w) (X_mem_lowIdeal w) fun i => m (.inr i)
    rw [h1] at h2
    exact lowIdeal_anti w (le_of_sum_eq hm hb _ h1) h2
  have key : ∀ n : ℕ, ∀ i, T^[n] 0 i - T^[n + 1] 0 i ∈ K ^ n := by
    intro n
    induction n with
    | zero => intro i; simp
    | succ n ih =>
      intro i
      rw [Function.iterate_succ_apply' T (n + 1), Function.iterate_succ_apply' T n]
      rw [Function.iterate_succ_apply' T n] at ih
      exact hstep n _ _ ih i
  obtain ⟨N, hN⟩ := exists_lt_nsmul hm₀ c
  refine ⟨T^[N] 0, fun i => ?_⟩
  have := lowIdeal_le_topIdeal w hN (lowIdeal_pow_le w m₀ N (key N i))
  rwa [Function.iterate_succ_apply' T N] at this

theorem dSnd_mem_lowIdeal (hH : IsBalanced w b H)
    (hdeg : ∀ m, H.coeff m ≠ 0 → 2 ≤ ∑ i, m (.inl i)) {s u : ι → MvPolynomial ι ℝ}
    (hs : ∀ i, s i ∈ lowIdeal w (w i)) (i : ι) :
    dSnd H s u i ∈ lowIdeal w b ∧ dSnd H s u i ∈ lowIdeal w (w i) := by
  have h1 : dSnd H s u i ∈ lowIdeal w b := aeval_mem_of_fst _ fun m hm => by
    have := prod_pow_mem_lowIdeal hs fun i => m (.inl i)
    rwa [(coeff_pderiv_inr hH hdeg i hm).1] at this
  refine ⟨h1, aeval_mem_of_fst _ fun m hm => ?_⟩
  have := prod_pow_mem_lowIdeal hs fun i => m (.inl i)
  rw [(coeff_pderiv_inr hH hdeg i hm).1] at this
  refine lowIdeal_anti w ?_ this
  rw [← (coeff_pderiv_inr hH hdeg i hm).2.1]
  exact le_self_add

/-- One step of the iteration for the second potential. -/
theorem solSnd_step (hH : IsBalanced w b H)
    (hdeg : ∀ m, H.coeff m ≠ 0 → 2 ≤ ∑ i, m (.inl i)) (G : MvPolynomial ι ℝ)
    (I : ℕ → Ideal (MvPolynomial ι ℝ)) (h0 : I 0 = ⊤) (hmul : ∀ d e, I d * I e ≤ I (d + e))
    (hanti : ∀ d e, d ≤ e → I e ≤ I d) (n : ℕ) {s u s' u' : ι → MvPolynomial ι ℝ}
    (hs : ∀ i, s i ∈ I 1) (hs' : ∀ i, s' i ∈ I 1) (h1 : ∀ i, s i - s' i ∈ I (n + 1))
    (h2 : ∀ i, u i - u' i ∈ I n) (i : ι) :
    (X i - dSnd H s u i) - (X i - dSnd H s' u' i) ∈ I (n + 2) ∧
    (aeval s (pderiv i G) - dFst H s u i) - (aeval s' (pderiv i G) - dFst H s' u' i) ∈
      I (n + 1) := by
  have d3 : ∀ m, (pderiv (.inr i) H).coeff m ≠ 0 → 2 ≤ ∑ i, m (.inl i) := fun m hmc =>
    (coeff_pderiv_inr hH hdeg i hmc).2.2
  have d4 : ∀ m, (pderiv (.inl i) H).coeff m ≠ 0 → 1 ≤ ∑ i, m (.inl i) := fun m hmc =>
    (coeff_pderiv_inl hH hdeg i hmc).2.2
  have h3 := aeval_sub_mem_of_filtration I h0 hmul hanti n hs hs' h1 h2 2 _ d3
  have h4 := aeval_sub_mem_of_filtration I h0 hmul hanti n hs hs' h1 h2 1 _ d4
  have h5 := aeval_sub_mem (𝕜 := ℝ) (I (n + 1)) h1 (pderiv i G)
  constructor
  · rw [sub_sub_sub_cancel_left, ← neg_sub]
    exact neg_mem h3
  · rw [sub_sub_sub_comm]
    exact Ideal.sub_mem _ h5 h4

theorem exists_solSnd (hw : ∀ i, 0 < w i) (hH : IsBalanced w b H)
    (hdeg : ∀ m, H.coeff m ≠ 0 → 2 ≤ ∑ i, m (.inl i)) (c : ℝ≥0) (G : MvPolynomial ι ℝ) :
    ∃ s u, SolSnd w c H G s u := by
  obtain ⟨m₀, hm₀, hm⟩ := exists_pos_le_weights w hw
  obtain ⟨s, u, hs0, hs1, hu1⟩ : ∃ s u : ℕ → ι → MvPolynomial ι ℝ, s 0 = X ∧
      (∀ n i, s (n + 1) i = X i - dSnd H (s n) (u n) i) ∧
      ∀ n i, u (n + 1) i = aeval (s n) (pderiv i G) - dFst H (s n) (u n) i := by
    let T : (ι → MvPolynomial ι ℝ) × (ι → MvPolynomial ι ℝ) →
        (ι → MvPolynomial ι ℝ) × (ι → MvPolynomial ι ℝ) := fun p =>
      (fun i => X i - dSnd H p.1 p.2 i, fun i => aeval p.1 (pderiv i G) - dFst H p.1 p.2 i)
    exact ⟨fun n => (T^[n] (X, 0)).1, fun n => (T^[n] (X, 0)).2, rfl,
      fun n i => congrFun (congrArg Prod.fst (Function.iterate_succ_apply' T n (X, 0))) i,
      fun n i => congrFun (congrArg Prod.snd (Function.iterate_succ_apply' T n (X, 0))) i⟩
  have hinv : ∀ n : ℕ, ∀ i, s n i ∈ lowIdeal w (w i) := by
    intro n
    induction n with
    | zero => intro i; rw [hs0]; exact X_mem_lowIdeal w i
    | succ n ih =>
      intro i
      rw [hs1]
      exact Ideal.sub_mem _ (X_mem_lowIdeal w i) (dSnd_mem_lowIdeal hH hdeg ih i).2
  obtain ⟨I, hI, h0, hmul, hanti⟩ := exists_low_filtration w m₀
  have hK : ∀ n : ℕ, ∀ i, s n i ∈ I 1 := fun n i => by
    rw [hI, one_smul]
    exact lowIdeal_anti w (hm i) (hinv n i)
  have key : ∀ n : ℕ, (∀ i, s n i - s (n + 1) i ∈ I (n + 1)) ∧
      ∀ i, u n i - u (n + 1) i ∈ I n := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun i => Ideal.sub_mem _ (hK 0 i) (hK 1 i), fun i => ?_⟩
      rw [h0]
      exact Submodule.mem_top
    | succ n ih =>
      have h1 := solSnd_step hH hdeg G I h0 hmul hanti n (hK n) (hK (n + 1)) ih.1 ih.2
      refine ⟨fun i => ?_, fun i => ?_⟩
      · rw [hs1 (n + 1), hs1 n]
        exact (h1 i).1
      · rw [hu1 (n + 1), hu1 n]
        exact (h1 i).2
  obtain ⟨N, hN⟩ := exists_lt_nsmul hm₀ c
  have hNtop : I N ≤ topIdeal w c := by
    rw [hI]
    exact lowIdeal_le_topIdeal w hN
  refine ⟨s N, u N, hinv N, fun i => ?_, fun i => ?_⟩
  · rw [← hs1]
    exact hNtop (hanti N (N + 1) (Nat.le_succ N) ((key N).1 i))
  · rw [← hu1]
    exact hNtop ((key N).2 i)

/-! ### The gradients of the new potentials -/

theorem pderiv_newFst [DecidableEq ι] {F : MvPolynomial ι ℝ} {σ : ι → MvPolynomial ι ℝ}
    (h : SolFst w c H F σ) (i : ι) :
    pderiv i (newFst H F σ) - (σ i + dSnd H σ X i) ∈ topIdeal w c := by
  have h1 : pderiv i (newFst H F σ) - (σ i + dSnd H σ X i) =
      ∑ k, (-(σ k - aeval (fun k => X k + dFst H σ X k) (pderiv k F))) *
        pderiv i (X k + dFst H σ X k) := by
    have hX : ∀ f : ι → MvPolynomial ι ℝ, ∑ k, f k * pderiv i (X k) = f i := by
      intro f
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [pderiv_X_of_ne hk]
      · simp
    rw [newFst, map_add, map_sub, pderiv_aeval_eq, pderiv_aeval_eq (Sum.elim σ X),
      Fintype.sum_sum_type, map_sum]
    simp only [Sum.elim_inl, Sum.elim_inr, hX, Derivation.leibniz, smul_eq_mul, map_add]
    have e1 : ∀ k, aeval (Sum.elim σ X) (pderiv (.inl k) H) = dFst H σ X k := fun _ => rfl
    have e2 : ∀ k, aeval (Sum.elim σ X) (pderiv (.inr k) H) = dSnd H σ X k := fun _ => rfl
    simp only [e1, e2, neg_sub, sub_mul, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      hX]
    ring
  rw [h1]
  exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (neg_mem (h k))

theorem pderiv_newSnd [DecidableEq ι] {G : MvPolynomial ι ℝ} {s u : ι → MvPolynomial ι ℝ}
    (h : SolSnd w c H G s u) (i : ι) : pderiv i (newSnd H G s u) - u i ∈ topIdeal w c := by
  have h1 : pderiv i (newSnd H G s u) - u i =
      (∑ k, (-(u k - (aeval s (pderiv k G) - dFst H s u k))) * pderiv i (s k)) +
        ∑ k, (-(s k - (X k - dSnd H s u k))) * pderiv i (u k) := by
    have hX : ∀ f : ι → MvPolynomial ι ℝ, ∑ k, f k * pderiv i (X k) = f i := by
      intro f
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [pderiv_X_of_ne hk]
      · simp
    rw [newSnd, map_sub, map_add, pderiv_aeval_eq, pderiv_aeval_eq (Sum.elim s u),
      Fintype.sum_sum_type, map_sum]
    have e1 : ∀ k, aeval (Sum.elim s u) (pderiv (.inl k) H) = dFst H s u k := fun _ => rfl
    have e2 : ∀ k, aeval (Sum.elim s u) (pderiv (.inr k) H) = dSnd H s u k := fun _ => rfl
    simp only [Sum.elim_inl, Sum.elim_inr, Derivation.leibniz, smul_eq_mul, map_sub, e1, e2,
      neg_sub, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, hX]
    ring
  rw [h1]
  exact Ideal.add_mem _ (Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (neg_mem (h.snd k)))
    (Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (neg_mem (h.fst k)))

/-! ### The stationary value -/

section Value

variable {a v σ0 s0 u0 z : ι → TimeRing ℝ}

/-- The equations `z = D a - ∂₂H (z, v)` and `s = D a - ∂₂H (s, u)` with `u = v` have the same
solution. -/
theorem sol_unique (hH : IsBalanced w b H) (hdeg : ∀ m, H.coeff m ≠ 0 → 2 ≤ ∑ i, m (.inl i))
    {m₀ : ℝ≥0} (hm₀ : 0 < m₀) (hs0 : ∀ i, s0 i ∈ filIdeal ℝ c m₀)
    (hz0 : ∀ i, z i ∈ filIdeal ℝ c m₀)
    (e2 : ∀ i, v i - u0 i ∈ highIdeal ℝ c)
    (e3 : ∀ i, s0 i - (dil w a i - dSnd H s0 u0 i) ∈ highIdeal ℝ c)
    (e6 : ∀ i, z i - (dil w a i - dSnd H z v i) ∈ highIdeal ℝ c) (i : ι) :
    s0 i - z i ∈ highIdeal ℝ c := by
  obtain ⟨I, hI, h0, hmul, hanti⟩ := exists_time_filtration c m₀
  have hI1 : I 1 = filIdeal ℝ c m₀ := by rw [hI, one_smul]
  have hhigh : ∀ n, highIdeal ℝ c ≤ I n := fun n => by
    rw [hI]; exact highIdeal_le_filIdeal c _
  rw [← hI1] at hs0 hz0
  have hsz : ∀ n : ℕ, ∀ i, s0 i - z i ∈ I (n + 1) := by
    intro n
    induction n with
    | zero => exact fun i => Ideal.sub_mem _ (hs0 i) (hz0 i)
    | succ n ih =>
      intro i
      have d3 : ∀ m, (pderiv (.inr i) H).coeff m ≠ 0 → 2 ≤ ∑ i, m (.inl i) := fun m hmc =>
        (coeff_pderiv_inr hH hdeg i hmc).2.2
      have hd := aeval_sub_mem_of_filtration I h0 hmul hanti n hs0 hz0 ih
        (fun i => hhigh n (by rw [← neg_sub]; exact neg_mem (e2 i))) 2 _ d3
      have h2 := hhigh (n + 2) (Ideal.sub_mem _ (e3 i) (e6 i))
      have h3 : s0 i - z i = (s0 i - (dil w a i - dSnd H s0 u0 i) -
          (z i - (dil w a i - dSnd H z v i))) - (dSnd H s0 u0 i - dSnd H z v i) := by ring
      rw [h3]
      exact Ideal.sub_mem _ h2 hd
  obtain ⟨N, hN⟩ := exists_lt_nsmul hm₀ c
  have h1 := hanti N (N + 1) (Nat.le_succ N) (hsz N i)
  rw [hI] at h1
  exact filIdeal_le_highIdeal hN h1

/-- A critical pair of the old potentials from one of the new potentials, with the same value. -/
theorem exists_crit_old (hw : ∀ i, 0 < w i) (hH : IsBalanced w b H)
    (hdeg : ∀ m, H.coeff m ≠ 0 → 2 ≤ ∑ i, m (.inl i)) {F G F₁ G₁ : MvPolynomial ι ℝ}
    (hs0 : ∀ i, s0 i ∈ filIdeal ℝ c (w i))
    (e1 : ∀ i, a i - (σ0 i + dSnd H σ0 (dil w v) i) ∈ highIdeal ℝ c)
    (e2 : ∀ i, v i - u0 i ∈ highIdeal ℝ c)
    (e3 : ∀ i, s0 i - (dil w a i - dSnd H s0 u0 i) ∈ highIdeal ℝ c)
    (e4 : ∀ i, u0 i - (aeval s0 (pderiv i G) - dFst H s0 u0 i) ∈ highIdeal ℝ c)
    (e5 : ∀ i, σ0 i - aeval (fun k => dil w v k + dFst H σ0 (dil w v) k) (pderiv i F) ∈
      highIdeal ℝ c)
    (hF₁ : aeval (dil w v) F₁ = aeval (fun k => dil w v k + dFst H σ0 (dil w v) k) F -
      ∑ k, σ0 k * dFst H σ0 (dil w v) k + aeval (Sum.elim σ0 (dil w v)) H)
    (hG₁ : aeval (dil w a) G₁ = aeval s0 G + ∑ k, (dil w a k - s0 k) * u0 k -
      aeval (Sum.elim s0 u0) H) :
    ∃ u1, IsCritMod c w F G σ0 u1 ∧
      critValue w F₁ G₁ a v - critValue w F G σ0 u1 ∈ highIdeal ℝ c := by
  obtain ⟨m₀, hm₀, hm⟩ := exists_pos_le_weights w hw
  obtain ⟨z, hz⟩ : ∃ z, z = dil w σ0 := ⟨_, rfl⟩
  have hz' : ∀ i, z i = tpow ℝ (w i) * σ0 i := fun i => by rw [hz]; rfl
  have ha' : ∀ i, dil w a i = tpow ℝ (w i) * a i := fun i => rfl
  -- the dilations and the derivatives of `H`
  have sh0 : aeval (Sum.elim z v) H = aeval (Sum.elim σ0 (dil w v)) H := by
    have := aeval_dil_shift (w := w) (r := 0) (r' := 0) (Q := H)
      (fun m hmc => by rw [(hH m hmc).1, (hH m hmc).2]) σ0 v
    rwa [tpow_zero, one_mul, one_mul, ← hz] at this
  have sh1 : ∀ i, tpow ℝ (w i) * dFst H z v i = dFst H σ0 (dil w v) i := by
    intro i
    have := aeval_dil_shift (w := w) (r := w i) (r' := 0) (Q := pderiv (.inl i) H)
      (fun m hmc => by
        obtain ⟨e1, e2, -⟩ := coeff_pderiv_inl hH hdeg i hmc
        rw [e1, e2, zero_add]) σ0 v
    rwa [tpow_zero, one_mul, ← hz] at this
  have sh2 : ∀ i, dSnd H z v i = tpow ℝ (w i) * dSnd H σ0 (dil w v) i := by
    intro i
    have := aeval_dil_shift (w := w) (r := 0) (r' := w i) (Q := pderiv (.inr i) H)
      (fun m hmc => by
        obtain ⟨e1, e2, -⟩ := coeff_pderiv_inr hH hdeg i hmc
        rw [e1, e2, zero_add]) σ0 v
    rwa [tpow_zero, one_mul, ← hz] at this
  have e6 : ∀ i, z i - (dil w a i - dSnd H z v i) ∈ highIdeal ℝ c := by
    intro i
    have h2 := (highIdeal ℝ c).mul_mem_left (-tpow ℝ (w i)) (e1 i)
    have h3 : z i - (dil w a i - dSnd H z v i) =
        -tpow ℝ (w i) * (a i - (σ0 i + dSnd H σ0 (dil w v) i)) := by
      rw [sh2, hz', ha']; ring
    rwa [h3]
  have hsz : ∀ i, s0 i - z i ∈ highIdeal ℝ c :=
    sol_unique hH hdeg hm₀ (fun i => filIdeal_anti c (hm i) (hs0 i))
      (fun i => by rw [hz']; exact filIdeal_anti c (hm i) (tpow_mem_filIdeal c _ _)) e2 e3 e6
  have hsub : ∀ Q : MvPolynomial (ι ⊕ ι) ℝ,
      aeval (Sum.elim s0 u0) Q - aeval (Sum.elim z v) Q ∈ highIdeal ℝ c := by
    intro Q
    refine aeval_sub_mem _ (fun x => ?_) Q
    rcases x with i | i
    · exact hsz i
    · have := neg_mem (e2 i)
      rwa [neg_sub] at this
  obtain ⟨u1, hu⟩ : ∃ u1 : ι → TimeRing ℝ, ∀ i, u1 i = v i + dFst H z v i := ⟨_, fun _ => rfl⟩
  have hu1 : dil w u1 = fun k => dil w v k + dFst H σ0 (dil w v) k := by
    funext k
    rw [← sh1 k]
    simp only [dil, hu, mul_add]
  refine ⟨u1, ⟨fun i => ?_, fun i => ?_⟩, ?_⟩
  · rw [hu1]
    exact e5 i
  · have h3 : u1 i - aeval z (pderiv i G) =
        (v i - u0 i) + (u0 i - (aeval s0 (pderiv i G) - dFst H s0 u0 i)) +
        (aeval s0 (pderiv i G) - aeval z (pderiv i G)) - (dFst H s0 u0 i - dFst H z v i) := by
      rw [hu]; ring
    rw [← hz, h3]
    exact Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.add_mem _ (e2 i) (e4 i))
      (aeval_sub_mem _ hsz _)) (hsub _)
  · have h4 : critValue w F₁ G₁ a v - critValue w F G σ0 u1 =
        (aeval s0 G - aeval z G) - (aeval (Sum.elim s0 u0) H - aeval (Sum.elim z v) H) +
        ∑ k, ((dil w a k - s0 k) * (-(v k - u0 k)) - (s0 k - z k) * v k) := by
      have h5 : ∀ k, tpow ℝ (w k) * σ0 k * u1 k =
          z k * v k + σ0 k * dFst H σ0 (dil w v) k := by
        intro k
        rw [← sh1 k, hu, hz']; ring
      have h6 : ∀ k, tpow ℝ (w k) * a k * v k = dil w a k * v k := fun k => rfl
      have h7 : ∀ k, (dil w a k - s0 k) * (-(v k - u0 k)) - (s0 k - z k) * v k =
          (dil w a k - s0 k) * u0 k - dil w a k * v k + z k * v k := fun k => by ring
      rw [critValue, critValue, hF₁, hG₁, sh0, hu1, ← hz]
      simp only [h5, h6, h7, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    rw [h4]
    refine Ideal.add_mem _ (Ideal.sub_mem _ (aeval_sub_mem _ hsz G) (hsub H)) ?_
    exact Ideal.sum_mem _ fun k _ => Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (neg_mem (e2 k)))
      (Ideal.mul_mem_right _ _ (hsz k))

end Value

theorem sameStat_new (hw : ∀ i, 0 < w i) (hH : IsBalanced w b H)
    (hdeg : ∀ m, H.coeff m ≠ 0 → 2 ≤ ∑ i, m (.inl i)) {F G : MvPolynomial ι ℝ}
    {σ s u : ι → MvPolynomial ι ℝ} (hσ : SolFst w c H F σ) (hsu : SolSnd w c H G s u) :
    SameStat c w F G w (newFst H F σ) (newSnd H G s u) := by
  classical
  intro a₀ u₀ a v h0 h1
  have evE : ∀ (y : ι → TimeRing ℝ) (Q : MvPolynomial (ι ⊕ ι) ℝ),
      aeval (dil w y) (aeval (Sum.elim σ X) Q : MvPolynomial ι ℝ) =
        aeval (Sum.elim (fun i => aeval (dil w y) (σ i)) (dil w y)) Q := by
    intro y Q
    rw [aeval_aeval_elim]
    simp only [aeval_X]
  have evF : ∀ i, aeval (dil w v) (dFst H σ X i) =
      dFst H (fun i => aeval (dil w v) (σ i)) (dil w v) i := fun i => evE v _
  have evF' : ∀ i, aeval (dil w v) (dSnd H σ X i) =
      dSnd H (fun i => aeval (dil w v) (σ i)) (dil w v) i := fun i => evE v _
  have evS : ∀ i, aeval (dil w a) (dFst H s u i) =
      dFst H (fun i => aeval (dil w a) (s i)) (fun i => aeval (dil w a) (u i)) i := fun i =>
    aeval_aeval_elim _ _ _ _
  have evS' : ∀ i, aeval (dil w a) (dSnd H s u i) =
      dSnd H (fun i => aeval (dil w a) (s i)) (fun i => aeval (dil w a) (u i)) i := fun i =>
    aeval_aeval_elim _ _ _ _
  obtain ⟨u1, hcrit, hval⟩ := exists_crit_old (c := c) (a := a) (v := v) (F := F) (G := G)
    (F₁ := newFst H F σ) (G₁ := newSnd H G s u)
    (σ0 := fun i => aeval (dil w v) (σ i)) (s0 := fun i => aeval (dil w a) (s i))
    (u0 := fun i => aeval (dil w a) (u i)) hw hH hdeg
    (fun i => aeval_dil_mem (hsu.low i) a)
    (fun i => by
      have h2 := aeval_dil_mem_highIdeal (pderiv_newFst hσ i) v
      rw [map_sub, map_add, evF'] at h2
      have := Ideal.add_mem _ (h1.left i) h2
      rwa [sub_add_sub_cancel] at this)
    (fun i => by
      have h2 := aeval_dil_mem_highIdeal (pderiv_newSnd hsu i) a
      rw [map_sub] at h2
      have := Ideal.add_mem _ (h1.right i) h2
      rwa [sub_add_sub_cancel] at this)
    (fun i => by
      have h2 := aeval_dil_mem_highIdeal (hsu.fst i) a
      rwa [map_sub, map_sub, evS', aeval_X] at h2)
    (fun i => by
      have h2 := aeval_dil_mem_highIdeal (hsu.snd i) a
      rwa [map_sub, map_sub, evS, aeval_aeval_single] at h2)
    (fun i => by
      have h2 := aeval_dil_mem_highIdeal (hσ i) v
      rw [map_sub, aeval_aeval_single] at h2
      simpa only [map_add, aeval_X, evF] using h2)
    (by
      rw [newFst, map_add, map_sub, aeval_aeval_single, map_sum, evE]
      simp only [map_add, map_mul, aeval_X, evF])
    (by
      rw [newSnd, map_sub, map_add, aeval_aeval_single, map_sum, aeval_aeval_elim]
      simp only [map_sub, map_mul, aeval_X])
  have h2 := sameStat_refl c w hw F G a₀ u₀ _ u1 h0 hcrit
  have h3 := Ideal.sub_mem _ h2 hval
  rwa [sub_sub_sub_cancel_right] at h3

end BalancedLin

end ContactRigidity
