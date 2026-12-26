-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Algebra.Filtration

/-!
# Substitution in two groups of variables and filtrations by weight

Auxiliary statements for balanced changes of coordinates: the ideals of polynomials of weight at
least `e`, the effect of a small change of the arguments on a polynomial in two groups of
variables, and the behaviour of balanced polynomials under dilations.
-/

@[expose] public section

open MvPolynomial
open scoped NNReal

namespace ContactRigidity

namespace BalancedLin

variable {ι : Type*} [Fintype ι]

/-! ### Ideals of polynomials -/

/-- The ideal of the polynomials in which only monomials of weight at least `e` occur. -/
noncomputable def lowIdeal (w : ι → ℝ≥0) (e : ℝ≥0) : Ideal (MvPolynomial ι ℝ) where
  carrier := {F | AtLeast w e F}
  zero_mem' := by intro m hm; exact absurd rfl hm
  add_mem' := by
    intro f g hf hg m hm
    by_cases hfm : f.coeff m = 0
    · refine hg m fun hgm => hm ?_
      rw [AddMonoidAlgebra.coeff_add, add_apply, hfm, hgm, add_zero]
    · exact hf m hfm
  smul_mem' := by
    classical
    intro g f hf m hm
    rw [smul_eq_mul, coeff_mul] at hm
    obtain ⟨⟨m₁, m₂⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hmem
    refine (hf m₂ (right_ne_zero_of_mul hne)).trans ?_
    rw [← hmem]
    simp only [monWeight, FunLike.coe_add, Pi.add_apply, Nat.cast_add, add_mul,
      Finset.sum_add_distrib]
    exact le_add_self

theorem mem_lowIdeal {w : ι → ℝ≥0} {e : ℝ≥0} {F : MvPolynomial ι ℝ} :
    F ∈ lowIdeal w e ↔ AtLeast w e F := Iff.rfl

/-- The ideal of the polynomials in which only monomials of weight larger than `c` occur. -/
noncomputable def topIdeal (w : ι → ℝ≥0) (c : ℝ≥0) : Ideal (MvPolynomial ι ℝ) where
  carrier := {F | HigherThan w c F}
  zero_mem' := by intro m hm; exact absurd rfl hm
  add_mem' := by
    intro f g hf hg m hm
    by_cases hfm : f.coeff m = 0
    · refine hg m fun hgm => hm ?_
      rw [AddMonoidAlgebra.coeff_add, add_apply, hfm, hgm, add_zero]
    · exact hf m hfm
  smul_mem' := by
    classical
    intro g f hf m hm
    rw [smul_eq_mul, coeff_mul] at hm
    obtain ⟨⟨m₁, m₂⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hmem
    refine (hf m₂ (right_ne_zero_of_mul hne)).trans_le ?_
    rw [← hmem]
    simp only [monWeight, FunLike.coe_add, Pi.add_apply, Nat.cast_add, add_mul,
      Finset.sum_add_distrib]
    exact le_add_self

theorem mem_topIdeal {w : ι → ℝ≥0} {c : ℝ≥0} {F : MvPolynomial ι ℝ} :
    F ∈ topIdeal w c ↔ HigherThan w c F := Iff.rfl

theorem topIdeal_anti (w : ι → ℝ≥0) {b c : ℝ≥0} (h : b ≤ c) : topIdeal w c ≤ topIdeal w b :=
  fun _ hF m hm => h.trans_lt (hF m hm)

theorem lowIdeal_anti (w : ι → ℝ≥0) {b c : ℝ≥0} (h : b ≤ c) : lowIdeal w c ≤ lowIdeal w b :=
  fun _ hF m hm => h.trans (hF m hm)

theorem lowIdeal_le_topIdeal (w : ι → ℝ≥0) {b c : ℝ≥0} (h : b < c) :
    lowIdeal w c ≤ topIdeal w b := fun _ hF m hm => h.trans_le (hF m hm)

theorem topIdeal_le_lowIdeal (w : ι → ℝ≥0) (b : ℝ≥0) : topIdeal w b ≤ lowIdeal w b :=
  fun _ hF m hm => (hF m hm).le

theorem lowIdeal_mul_le (w : ι → ℝ≥0) (e e' : ℝ≥0) :
    lowIdeal w e * lowIdeal w e' ≤ lowIdeal w (e + e') := by
  classical
  rw [Ideal.mul_le]
  intro f hf g hg m hm
  rw [coeff_mul] at hm
  obtain ⟨⟨m₁, m₂⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hmem
  rw [← hmem]
  have h1 := add_le_add (hf m₁ (left_ne_zero_of_mul hne)) (hg m₂ (right_ne_zero_of_mul hne))
  refine h1.trans (le_of_eq ?_)
  simp only [monWeight, FunLike.coe_add, Pi.add_apply, Nat.cast_add, add_mul,
    Finset.sum_add_distrib]

theorem mem_lowIdeal_zero (w : ι → ℝ≥0) (F : MvPolynomial ι ℝ) : F ∈ lowIdeal w 0 :=
  fun _ _ => zero_le

theorem lowIdeal_pow_le (w : ι → ℝ≥0) (e : ℝ≥0) (n : ℕ) :
    lowIdeal w e ^ n ≤ lowIdeal w (n • e) := by
  induction n with
  | zero => intro F _; rw [zero_smul]; exact mem_lowIdeal_zero w F
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact (Ideal.mul_mono_left ih).trans (lowIdeal_mul_le w _ _)

/-- The multiples of a positive number `e` give a multiplicative filtration. -/
theorem exists_low_filtration (w : ι → ℝ≥0) (e : ℝ≥0) :
    ∃ I : ℕ → Ideal (MvPolynomial ι ℝ), (∀ n, I n = lowIdeal w (n • e)) ∧ I 0 = ⊤ ∧
      (∀ d d', I d * I d' ≤ I (d + d')) ∧ ∀ d d', d ≤ d' → I d' ≤ I d := by
  refine ⟨fun n => lowIdeal w (n • e), fun _ => rfl, ?_, fun d d' => ?_, fun d d' h => ?_⟩
  · refine eq_top_iff.2 fun F _ => ?_
    change F ∈ lowIdeal w ((0 : ℕ) • e)
    rw [zero_smul]; exact mem_lowIdeal_zero w F
  · change _ ≤ lowIdeal w ((d + d') • e)
    rw [add_nsmul]; exact lowIdeal_mul_le w _ _
  · exact lowIdeal_anti w (nsmul_le_nsmul_left zero_le h)

/-- The same in the ring of formal times. -/
theorem exists_time_filtration (c e : ℝ≥0) :
    ∃ I : ℕ → Ideal (TimeRing ℝ), (∀ n, I n = filIdeal ℝ c (n • e)) ∧ I 0 = ⊤ ∧
      (∀ d d', I d * I d' ≤ I (d + d')) ∧ ∀ d d', d ≤ d' → I d' ≤ I d := by
  refine ⟨fun n => filIdeal ℝ c (n • e), fun _ => rfl, ?_, fun d d' => ?_, fun d d' h => ?_⟩
  · refine eq_top_iff.2 fun F _ => ?_
    change F ∈ filIdeal ℝ c ((0 : ℕ) • e)
    rw [zero_smul]; exact mem_filIdeal_zero c F
  · change _ ≤ filIdeal ℝ c ((d + d') • e)
    rw [add_nsmul]
    exact Ideal.mul_le.2 fun f hf g hg => mul_mem_filIdeal hf hg
  · exact filIdeal_anti c (nsmul_le_nsmul_left zero_le h)

theorem X_mem_lowIdeal (w : ι → ℝ≥0) (i : ι) : (X i : MvPolynomial ι ℝ) ∈ lowIdeal w (w i) := by
  classical
  intro m hm
  rw [coeff_X] at hm
  have hmi : m = Finsupp.single i 1 := by
    by_contra hcon
    exact hm (ite_eq_right hcon)
  rw [hmi]
  refine le_of_eq ?_
  unfold monWeight
  rw [Finset.sum_eq_single i]
  · simp
  · intro s _ hs; simp [Ne.symm hs]
  · simp

theorem prod_pow_mem_lowIdeal {w : ι → ℝ≥0} {x : ι → MvPolynomial ι ℝ}
    (hx : ∀ i, x i ∈ lowIdeal w (w i)) (n : ι → ℕ) :
    ∏ i, x i ^ n i ∈ lowIdeal w (∑ i, (n i : ℝ≥0) * w i) := by
  classical
  have key : ∀ s : Finset ι, ∏ i ∈ s, x i ^ n i ∈ lowIdeal w (∑ i ∈ s, (n i : ℝ≥0) * w i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using mem_lowIdeal_zero w 1
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      refine lowIdeal_mul_le w _ _ (Ideal.mul_mem_mul ?_ ih)
      have := lowIdeal_pow_le w (w i) (n i) (Ideal.pow_mem_pow (hx i) (n i))
      rwa [nsmul_eq_mul] at this
  exact key Finset.univ

/-- With `m` a lower bound of the weights, the polynomials without constant term are those of
weight at least `m`. -/
theorem mem_lowIdeal_of_constantCoeff {w : ι → ℝ≥0} {e : ℝ≥0} (he : ∀ i, e ≤ w i)
    {F : MvPolynomial ι ℝ} (hF : constantCoeff F = 0) : F ∈ lowIdeal w e := by
  intro m hm
  have hm0 : m ≠ 0 := by rintro rfl; exact hm hF
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hm0 (Finsupp.ext hcon)
  calc e ≤ w i := he i
    _ = 1 * w i := (one_mul _).symm
    _ ≤ (m i : ℝ≥0) * w i := by
        gcongr; exact_mod_cast Nat.one_le_iff_ne_zero.2 hi
    _ ≤ _ := Finset.single_le_sum (f := fun i => (m i : ℝ≥0) * w i) (fun _ _ => zero_le)
        (Finset.mem_univ i)

theorem constantCoeff_of_mem_topIdeal {w : ι → ℝ≥0} {c : ℝ≥0} {F : MvPolynomial ι ℝ}
    (hF : F ∈ topIdeal w c) : constantCoeff F = 0 := by
  by_contra hcon
  have := hF 0 hcon
  simp [monWeight] at this

theorem constantCoeff_of_mem_lowIdeal {w : ι → ℝ≥0} {e : ℝ≥0} (he : 0 < e) {F : MvPolynomial ι ℝ}
    (hF : F ∈ lowIdeal w e) : constantCoeff F = 0 := by
  by_contra hcon
  have := hF 0 hcon
  simp only [monWeight, FunLike.coe_zero, Pi.zero_apply, Nat.cast_zero, zero_mul,
    Finset.sum_const_zero, nonpos_iff_eq_zero] at this
  exact he.ne' this

theorem aeval_dil_mem_highIdeal {w : ι → ℝ≥0} {c : ℝ≥0} {F : MvPolynomial ι ℝ}
    (hF : F ∈ topIdeal w c) (x : ι → TimeRing ℝ) : aeval (dil w x) F ∈ highIdeal ℝ c := by
  rw [aeval_dil_eq]
  refine Ideal.sum_mem _ fun m hm => ?_
  exact filIdeal_le_highIdeal (hF m (MvPolynomial.mem_support_iff.1 hm))
    (tpow_mem_filIdeal c _ _)

/-! ### Polynomials in two groups of variables -/

variable {A : Type*} [CommRing A] [Algebra ℝ A]

theorem aeval_elim_eq (x y : ι → A) (Q : MvPolynomial (ι ⊕ ι) ℝ) :
    aeval (Sum.elim x y) Q = ∑ m ∈ Q.support, algebraMap ℝ A (Q.coeff m) *
      ((∏ i, x i ^ m (.inl i)) * ∏ i, y i ^ m (.inr i)) := by
  classical
  rw [aeval_def, eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Fintype.prod_sum_type]
  rfl

omit [Fintype ι] in
theorem aeval_aeval_elim {κ B : Type*} [CommRing B] [Algebra ℝ B] (z : κ → B)
    (x y : ι → MvPolynomial κ ℝ) (Q : MvPolynomial (ι ⊕ ι) ℝ) :
    aeval z (aeval (Sum.elim x y) Q) =
      aeval (Sum.elim (fun i => aeval z (x i)) (fun i => aeval z (y i))) Q := by
  induction Q using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f s hf => rcases s with s | s <;> simp [hf]

omit [Fintype ι] in
theorem aeval_aeval_single {κ B : Type*} [CommRing B] [Algebra ℝ B] (z : κ → B)
    (x : ι → MvPolynomial κ ℝ) (Q : MvPolynomial ι ℝ) :
    aeval z (aeval x Q) = aeval (fun i => aeval z (x i)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f s hf => simp [hf]

/-- The chain rule. -/
theorem pderiv_aeval_eq {κ κ' : Type*} [Fintype κ] (f : κ → MvPolynomial κ' ℝ) (i : κ')
    (P : MvPolynomial κ ℝ) :
    pderiv i (aeval f P) = ∑ k, aeval f (pderiv k P) * pderiv i (f k) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ, add_mul, Finset.sum_add_distrib]
  | mul_X P s hP =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, map_add, hP, add_mul,
      Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single s]
      · simp
      · intro k _ hk; simp [pderiv_X_of_ne (Ne.symm hk)]
      · simp
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring

/-- Change of the first group of arguments. -/
theorem aeval_fst_sub_mem (K S : Ideal A) {x x' y : ι → A} (hx : ∀ i, x i - x' i ∈ K)
    {Q : MvPolynomial (ι ⊕ ι) ℝ} (hy : ∀ m, Q.coeff m ≠ 0 → ∏ i, y i ^ m (.inr i) ∈ S) :
    aeval (Sum.elim x y) Q - aeval (Sum.elim x' y) Q ∈ K * S := by
  classical
  rw [aeval_elim_eq, aeval_elim_eq, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun m hm => ?_
  have h1 : ∏ i, x i ^ m (.inl i) - ∏ i, x' i ^ m (.inl i) ∈ K := by
    have := aeval_sub_mem (𝕜 := ℝ) K hx (∏ i, X i ^ m (.inl i) : MvPolynomial ι ℝ)
    simpa using this
  have h2 := Ideal.mul_mem_left (K * S) (algebraMap ℝ A (Q.coeff m))
    (Ideal.mul_mem_mul h1 (hy m (MvPolynomial.mem_support_iff.1 hm)))
  convert h2 using 1
  ring

/-- Change of the second group of arguments. -/
theorem aeval_snd_sub_mem (K S : Ideal A) {x y y' : ι → A} (hy : ∀ i, y i - y' i ∈ K)
    {Q : MvPolynomial (ι ⊕ ι) ℝ} (hx : ∀ m, Q.coeff m ≠ 0 → ∏ i, x i ^ m (.inl i) ∈ S) :
    aeval (Sum.elim x y) Q - aeval (Sum.elim x y') Q ∈ K * S := by
  classical
  rw [aeval_elim_eq, aeval_elim_eq, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun m hm => ?_
  have h1 : ∏ i, y i ^ m (.inr i) - ∏ i, y' i ^ m (.inr i) ∈ K := by
    have := aeval_sub_mem (𝕜 := ℝ) K hy (∏ i, X i ^ m (.inr i) : MvPolynomial ι ℝ)
    simpa using this
  have h2 := Ideal.mul_mem_left (K * S) (algebraMap ℝ A (Q.coeff m))
    (Ideal.mul_mem_mul h1 (hx m (MvPolynomial.mem_support_iff.1 hm)))
  convert h2 using 1
  ring

theorem aeval_mem_of_fst (S : Ideal A) {x y : ι → A} {Q : MvPolynomial (ι ⊕ ι) ℝ}
    (hx : ∀ m, Q.coeff m ≠ 0 → ∏ i, x i ^ m (.inl i) ∈ S) : aeval (Sum.elim x y) Q ∈ S := by
  rw [aeval_elim_eq]
  exact Ideal.sum_mem _ fun m hm => Ideal.mul_mem_left _ _
    (Ideal.mul_mem_right _ _ (hx m (MvPolynomial.mem_support_iff.1 hm)))

theorem aeval_mem_of_snd (S : Ideal A) {x y : ι → A} {Q : MvPolynomial (ι ⊕ ι) ℝ}
    (hy : ∀ m, Q.coeff m ≠ 0 → ∏ i, y i ^ m (.inr i) ∈ S) : aeval (Sum.elim x y) Q ∈ S := by
  rw [aeval_elim_eq]
  exact Ideal.sum_mem _ fun m hm => Ideal.mul_mem_left _ _
    (Ideal.mul_mem_left _ _ (hy m (MvPolynomial.mem_support_iff.1 hm)))

/-- Change of both groups of arguments for a polynomial of degree at least `d` in the first
group. The arguments of the first group lie in `K`, and `E d` contains the errors of degree
`d`. -/
theorem aeval_sub_mem_of_degree (K : Ideal A) (E : ℕ → Ideal A)
    (hE : ∀ d e, E d * K ^ e ≤ E (d + e)) (hanti : ∀ d e, d ≤ e → E e ≤ E d)
    {x x' y y' : ι → A} (hx : ∀ i, x i ∈ K) (hx' : ∀ i, x' i ∈ K)
    (hxx : ∀ i, x i - x' i ∈ E 1) (hyy : ∀ i, y i - y' i ∈ E 0) {d : ℕ}
    {Q : MvPolynomial (ι ⊕ ι) ℝ} (hQ : ∀ m, Q.coeff m ≠ 0 → d ≤ ∑ i, m (.inl i)) :
    aeval (Sum.elim x y) Q - aeval (Sum.elim x' y') Q ∈ E d := by
  classical
  let P : ℕ → A → A → Prop := fun d v v' => v ∈ K ^ d ∧ v' ∈ K ^ d ∧ v - v' ∈ E d
  have hmul : ∀ {d e v v' z z'}, P d v v' → P e z z' → P (d + e) (v * z) (v' * z') := by
    intro d e v v' z z' h1 h2
    refine ⟨by rw [pow_add]; exact Ideal.mul_mem_mul h1.1 h2.1,
      by rw [pow_add]; exact Ideal.mul_mem_mul h1.2.1 h2.2.1, ?_⟩
    have : v * z - v' * z' = (v - v') * z + (z - z') * v' := by ring
    rw [this]
    refine Ideal.add_mem _ (hE d e (Ideal.mul_mem_mul h1.2.2 h2.1)) ?_
    rw [add_comm]
    exact hE e d (Ideal.mul_mem_mul h2.2.2 h1.2.1)
  have hone : P 0 1 1 := by simp [P]
  have hpow : ∀ {d v v'} (n : ℕ), P d v v' → P (n * d) (v ^ n) (v' ^ n) := by
    intro d v v' n h
    induction n with
    | zero => simpa using hone
    | succ n ih =>
      rw [pow_succ, pow_succ, Nat.succ_mul]
      exact hmul ih h
  have hprod : ∀ (d : ℕ) (v v' : ι → A), (∀ i, P d (v i) (v' i)) → ∀ (n : ι → ℕ) (s : Finset ι),
      P (∑ i ∈ s, n i * d) (∏ i ∈ s, v i ^ n i) (∏ i ∈ s, v' i ^ n i) := by
    intro d v v' h n s
    induction s using Finset.induction_on with
    | empty => simpa using hone
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi]
      exact hmul (hpow (n i) (h i)) ih
  rw [aeval_elim_eq, aeval_elim_eq, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun m hm => ?_
  have h1 := hprod 1 x x' (fun i => ⟨by simpa using hx i, by simpa using hx' i, hxx i⟩)
    (fun i => m (.inl i)) Finset.univ
  have h2 := hprod 0 y y' (fun i => ⟨by simp, by simp, hyy i⟩) (fun i => m (.inr i)) Finset.univ
  have h3 := (hmul h1 h2).2.2
  simp only [mul_one, mul_zero, Finset.sum_const_zero, add_zero] at h3
  have h4 := Ideal.mul_mem_left (E d) (algebraMap ℝ A (Q.coeff m))
    (hanti _ _ (hQ m (MvPolynomial.mem_support_iff.1 hm)) h3)
  rwa [mul_sub] at h4

/-- The same for a multiplicative filtration: if the arguments of the first group have order one
and the errors have order `n + 1` and `n`, then the error of the value has order `n + d`. -/
theorem aeval_sub_mem_of_filtration (I : ℕ → Ideal A) (h0 : I 0 = ⊤)
    (hmul : ∀ d e, I d * I e ≤ I (d + e)) (hanti : ∀ d e, d ≤ e → I e ≤ I d) (n : ℕ)
    {x x' y y' : ι → A} (hx : ∀ i, x i ∈ I 1) (hx' : ∀ i, x' i ∈ I 1)
    (hxx : ∀ i, x i - x' i ∈ I (n + 1)) (hyy : ∀ i, y i - y' i ∈ I n) (d : ℕ)
    (Q : MvPolynomial (ι ⊕ ι) ℝ) (hQ : ∀ m, Q.coeff m ≠ 0 → d ≤ ∑ i, m (.inl i)) :
    aeval (Sum.elim x y) Q - aeval (Sum.elim x' y') Q ∈ I (n + d) := by
  have hpow : ∀ e : ℕ, I 1 ^ e ≤ I e := by
    intro e
    induction e with
    | zero => rw [h0]; exact le_top
    | succ e ih =>
      rw [pow_succ]
      exact (Ideal.mul_mono_left ih).trans (hmul e 1)
  refine aeval_sub_mem_of_degree (I 1) (fun d => I (n + d)) (fun d e => ?_) (fun d e hde => ?_)
    hx hx' hxx (fun i => ?_) hQ
  · have h1 := (Ideal.mul_mono_right (hpow e)).trans (hmul (n + d) e)
    rwa [add_assoc] at h1
  · exact hanti _ _ (by omega)
  · exact hyy i

/-! ### Balanced polynomials -/

theorem aeval_dil_shift {w : ι → ℝ≥0} {r r' : ℝ≥0} {Q : MvPolynomial (ι ⊕ ι) ℝ}
    (hQ : ∀ m, Q.coeff m ≠ 0 → r + ∑ i, (m (.inl i) : ℝ≥0) * w i =
      r' + ∑ i, (m (.inr i) : ℝ≥0) * w i) (x y : ι → TimeRing ℝ) :
    tpow ℝ r * aeval (Sum.elim (dil w x) y) Q = tpow ℝ r' * aeval (Sum.elim x (dil w y)) Q := by
  rw [aeval_elim_eq, aeval_elim_eq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h1 := congrArg (tpow ℝ) (hQ m (MvPolynomial.mem_support_iff.1 hm))
  rw [tpow_add, tpow_add] at h1
  simp only [dil, mul_pow, Finset.prod_mul_distrib, tpow_pow, prod_tpow]
  linear_combination (algebraMap ℝ (TimeRing ℝ) (Q.coeff m) * (∏ i, x i ^ m (.inl i)) *
    ∏ i, y i ^ m (.inr i)) * h1

variable {w : ι → ℝ≥0} {b : ℝ≥0} {H : MvPolynomial (ι ⊕ ι) ℝ}

theorem coeff_pderiv_inl (hH : IsBalanced w b H)
    (hdeg : ∀ m, H.coeff m ≠ 0 → 2 ≤ ∑ i, m (.inl i)) (k : ι) {m : ι ⊕ ι →₀ ℕ}
    (hm : (pderiv (.inl k) H).coeff m ≠ 0) :
    w k + ∑ i, (m (.inl i) : ℝ≥0) * w i = b ∧ ∑ i, (m (.inr i) : ℝ≥0) * w i = b ∧
      1 ≤ ∑ i, m (.inl i) := by
  classical
  rw [coeff_pderiv] at hm
  have hc := left_ne_zero_of_mul hm
  obtain ⟨h1, h2⟩ := hH _ hc
  have h3 := hdeg _ hc
  have e1 : ∀ i, (m + Finsupp.single (Sum.inl k) 1 : ι ⊕ ι →₀ ℕ) (.inl i) =
      m (.inl i) + if i = k then 1 else 0 := by
    intro i
    rw [Finsupp.add_apply, Finsupp.single_apply]
    congr 1
    simp [eq_comm]
  have e2 : ∀ i, (m + Finsupp.single (Sum.inl k) 1 : ι ⊕ ι →₀ ℕ) (.inr i) = m (.inr i) := by
    intro i
    rw [Finsupp.add_apply, Finsupp.single_apply]
    simp
  simp only [e1, e2] at h1 h2 h3
  refine ⟨?_, h2, ?_⟩
  · rw [← h1]
    simp [add_mul, Finset.sum_add_distrib, add_comm]
  · rw [Finset.sum_add_distrib] at h3
    simp at h3
    omega

theorem coeff_pderiv_inr (hH : IsBalanced w b H)
    (hdeg : ∀ m, H.coeff m ≠ 0 → 2 ≤ ∑ i, m (.inl i)) (k : ι) {m : ι ⊕ ι →₀ ℕ}
    (hm : (pderiv (.inr k) H).coeff m ≠ 0) :
    ∑ i, (m (.inl i) : ℝ≥0) * w i = b ∧ w k + ∑ i, (m (.inr i) : ℝ≥0) * w i = b ∧
      2 ≤ ∑ i, m (.inl i) := by
  classical
  rw [coeff_pderiv] at hm
  have hc := left_ne_zero_of_mul hm
  obtain ⟨h1, h2⟩ := hH _ hc
  have h3 := hdeg _ hc
  have e1 : ∀ i, (m + Finsupp.single (Sum.inr k) 1 : ι ⊕ ι →₀ ℕ) (.inr i) =
      m (.inr i) + if i = k then 1 else 0 := by
    intro i
    rw [Finsupp.add_apply, Finsupp.single_apply]
    congr 1
    simp [eq_comm]
  have e2 : ∀ i, (m + Finsupp.single (Sum.inr k) 1 : ι ⊕ ι →₀ ℕ) (.inl i) = m (.inl i) := by
    intro i
    rw [Finsupp.add_apply, Finsupp.single_apply]
    simp
  simp only [e1, e2] at h1 h2 h3
  refine ⟨h1, ?_, h3⟩
  rw [← h2]
  simp [add_mul, Finset.sum_add_distrib, add_comm]

end BalancedLin

end ContactRigidity
