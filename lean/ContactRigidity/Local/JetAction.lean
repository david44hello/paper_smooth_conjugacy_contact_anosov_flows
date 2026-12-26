-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Algebra.Filtration

/-!
# The action of a generating function on potentials

For a polynomial `H (σ, X)` and a potential `f` the stationary value of
`f (υ) - σ · υ + σ · X + H (σ, X)` over `σ, υ` is a new potential. It is studied modulo polynomials
of high weight. The change of the potential has higher order than the potential itself, and this
solves recurrences for sequences of potentials. -/

@[expose] public section

open MvPolynomial
open scoped NNReal

namespace ContactRigidity

variable {𝕜 : Type*} [CommRing 𝕜] {ι : Type*} [Fintype ι]

theorem monWeight_add_fun (v : ι → ℝ≥0) (m n : ι →₀ ℕ) :
    monWeight v (m + n) = monWeight v m + monWeight v n := by
  simp [monWeight, add_mul, Finset.sum_add_distrib]

theorem monWeight_single_nat [DecidableEq ι] (v : ι → ℝ≥0) (i : ι) (n : ℕ) :
    monWeight v (Finsupp.single i n) = n * v i := by
  rw [monWeight, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · simp

/-- The polynomials in which every monomial has weight at least `e`. -/
def wIdeal (𝕜 : Type*) [CommRing 𝕜] (v : ι → ℝ≥0) (e : ℝ≥0) : Ideal (MvPolynomial ι 𝕜) where
  carrier := {p | ∀ m, monWeight v m < e → p.coeff m = 0}
  add_mem' := by
    intro p q hp hq m hm
    change (p + q).coeff m = 0
    simp [hp m hm, hq m hm]
  zero_mem' := by intro m _; simp
  smul_mem' := by
    classical
    intro p q hq m hm
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [hq x.2, mul_zero]
    refine lt_of_le_of_lt ?_ hm
    rw [← hx, monWeight_add_fun]
    exact le_add_of_nonneg_left (by positivity)

theorem mem_wIdeal {v : ι → ℝ≥0} {e : ℝ≥0} {p : MvPolynomial ι 𝕜} :
    p ∈ wIdeal 𝕜 v e ↔ ∀ m, monWeight v m < e → p.coeff m = 0 := Iff.rfl

theorem mem_wIdeal_iff_atLeast {v : ι → ℝ≥0} {e : ℝ≥0} {p : MvPolynomial ι 𝕜} :
    p ∈ wIdeal 𝕜 v e ↔ AtLeast v e p := by
  rw [mem_wIdeal]
  exact forall_congr' fun m => ⟨fun h h0 => not_lt.1 fun h1 => h0 (h h1),
    fun h h1 => by_contra fun h0 => absurd h1 (not_lt.2 (h h0))⟩

theorem mem_wIdeal_zero (v : ι → ℝ≥0) (p : MvPolynomial ι 𝕜) : p ∈ wIdeal 𝕜 v 0 :=
  fun _ h => absurd h (not_lt.2 (by positivity))

theorem wIdeal_anti (v : ι → ℝ≥0) {e e' : ℝ≥0} (h : e ≤ e') : wIdeal 𝕜 v e' ≤ wIdeal 𝕜 v e :=
  fun _ hp m hm => hp m (hm.trans_le h)

theorem mul_mem_wIdeal {v : ι → ℝ≥0} {e e' : ℝ≥0} {p q : MvPolynomial ι 𝕜}
    (hp : p ∈ wIdeal 𝕜 v e) (hq : q ∈ wIdeal 𝕜 v e') : p * q ∈ wIdeal 𝕜 v (e + e') := by
  classical
  intro m hm
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases h1 : monWeight v x.1 < e
  · rw [hp _ h1, zero_mul]
  · have h2 : monWeight v x.2 < e' := by
      by_contra h2
      rw [← hx, monWeight_add_fun] at hm
      exact absurd hm (not_lt.2 (add_le_add (not_lt.1 h1) (not_lt.1 h2)))
    rw [hq _ h2, mul_zero]

theorem monomial_mem_wIdeal {v : ι → ℝ≥0} {e : ℝ≥0} {m : ι →₀ ℕ} (h : e ≤ monWeight v m) (z : 𝕜) :
    monomial m z ∈ wIdeal 𝕜 v e := by
  classical
  intro n hn
  rw [coeff_monomial, ite_eq_right]
  rintro rfl
  exact absurd hn (not_lt.2 h)

theorem X_mem_wIdeal (v : ι → ℝ≥0) (i : ι) : (X i : MvPolynomial ι 𝕜) ∈ wIdeal 𝕜 v (v i) := by
  classical
  refine monomial_mem_wIdeal (m := Finsupp.single i 1) ?_ 1
  rw [monWeight_single_nat]; simp

theorem pderiv_mem_wIdeal {v : ι → ℝ≥0} {e : ℝ≥0} {p : MvPolynomial ι 𝕜}
    (hp : p ∈ wIdeal 𝕜 v e) (i : ι) : pderiv i p ∈ wIdeal 𝕜 v (e - v i) :=
  mem_wIdeal_iff_atLeast.2 (atLeast_pderiv (mem_wIdeal_iff_atLeast.1 hp) i)

theorem constantCoeff_eq_zero_of_mem {v : ι → ℝ≥0} {e : ℝ≥0} (he : 0 < e) {p : MvPolynomial ι 𝕜}
    (hp : p ∈ wIdeal 𝕜 v e) : constantCoeff p = 0 := by
  rw [constantCoeff_eq]
  exact hp 0 (by simpa [monWeight] using he)

theorem pow_mem_wIdeal {v : ι → ℝ≥0} {e : ℝ≥0} {p : MvPolynomial ι 𝕜} (hp : p ∈ wIdeal 𝕜 v e)
    (n : ℕ) : p ^ n ∈ wIdeal 𝕜 v (n * e) := by
  induction n with
  | zero => simpa using mem_wIdeal_zero v _
  | succ n ih =>
    rw [pow_succ]
    have := mul_mem_wIdeal ih hp
    convert this using 2
    push_cast; ring

theorem prod_mem_wIdeal {τ : Type*} (s : Finset τ) {v : ι → ℝ≥0} {e : τ → ℝ≥0}
    {p : τ → MvPolynomial ι 𝕜} (hp : ∀ i, p i ∈ wIdeal 𝕜 v (e i)) :
    ∏ i ∈ s, p i ∈ wIdeal 𝕜 v (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mem_wIdeal_zero v _
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_wIdeal (hp i) ih

/-- Substitution of arguments of the right weights. -/
theorem aeval_mem_wIdeal {v : ι → ℝ≥0} {e : ℝ≥0} {p : MvPolynomial ι 𝕜} (hp : p ∈ wIdeal 𝕜 v e)
    {y : ι → MvPolynomial ι 𝕜} (hy : ∀ i, y i ∈ wIdeal 𝕜 v (v i)) :
    aeval y p ∈ wIdeal 𝕜 v e := by
  rw [aeval_def, eval₂_eq']
  refine Ideal.sum_mem _ fun m hm => Ideal.mul_mem_left _ _ ?_
  have h1 : e ≤ monWeight v m := by
    by_contra h
    exact (MvPolynomial.mem_support_iff.1 hm) (hp m (not_le.1 h))
  exact wIdeal_anti v h1 (prod_mem_wIdeal _ fun i => pow_mem_wIdeal (hy i) _)

/-- A substitution that is the identity up to higher weight. -/
theorem aeval_sub_self_mem_wIdeal {v : ι → ℝ≥0} {e m : ℝ≥0} {p : MvPolynomial ι 𝕜}
    (hp : p ∈ wIdeal 𝕜 v e) {y : ι → MvPolynomial ι 𝕜}
    (hy : ∀ i, y i - X i ∈ wIdeal 𝕜 v (v i + m)) :
    aeval y p - p ∈ wIdeal 𝕜 v (e + m) := by
  classical
  have hy' : ∀ i, y i ∈ wIdeal 𝕜 v (v i) := fun i => by
    have := Ideal.add_mem _ (wIdeal_anti v (le_add_of_nonneg_right (by positivity)) (hy i))
      (X_mem_wIdeal (𝕜 := 𝕜) v i)
    simpa using this
  have hmon : ∀ μ : ι →₀ ℕ, aeval y (monomial μ (1 : 𝕜)) - monomial μ (1 : 𝕜) ∈
      wIdeal 𝕜 v (monWeight v μ + m) := by
    have hadd : ∀ μ ν : ι →₀ ℕ,
        aeval y (monomial μ (1 : 𝕜)) - monomial μ (1 : 𝕜) ∈ wIdeal 𝕜 v (monWeight v μ + m) →
        aeval y (monomial ν (1 : 𝕜)) - monomial ν (1 : 𝕜) ∈ wIdeal 𝕜 v (monWeight v ν + m) →
        aeval y (monomial (μ + ν) (1 : 𝕜)) - monomial (μ + ν) (1 : 𝕜) ∈
          wIdeal 𝕜 v (monWeight v (μ + ν) + m) := by
      intro μ ν h1 h2
      have h3 : (monomial (μ + ν) (1 : 𝕜) : MvPolynomial ι 𝕜) = monomial μ 1 * monomial ν 1 := by
        rw [monomial_mul_monomial, one_mul]
      have h4 : aeval y (monomial ν (1 : 𝕜)) ∈ wIdeal 𝕜 v (monWeight v ν) :=
        aeval_mem_wIdeal (monomial_mem_wIdeal le_rfl _) hy'
      have h5 := mul_mem_wIdeal h1 h4
      have h6 := mul_mem_wIdeal (monomial_mem_wIdeal (𝕜 := 𝕜) (le_refl (monWeight v μ)) 1) h2
      rw [h3, map_mul, monWeight_add_fun]
      have h7 : aeval y (monomial μ (1 : 𝕜)) * aeval y (monomial ν (1 : 𝕜))
          - monomial μ (1 : 𝕜) * monomial ν (1 : 𝕜) =
          (aeval y (monomial μ (1 : 𝕜)) - monomial μ (1 : 𝕜)) * aeval y (monomial ν (1 : 𝕜)) +
          monomial μ (1 : 𝕜) * (aeval y (monomial ν (1 : 𝕜)) - monomial ν (1 : 𝕜)) := by ring
      rw [h7]
      refine Ideal.add_mem _ (wIdeal_anti v (le_of_eq ?_) h5) (wIdeal_anti v (le_of_eq ?_) h6) <;>
        ring
    have h1 : ∀ i, aeval y (monomial (Finsupp.single i 1) (1 : 𝕜)) -
        monomial (Finsupp.single i 1) (1 : 𝕜) ∈
        wIdeal 𝕜 v (monWeight v (Finsupp.single i 1) + m) := by
      intro i
      have : (monomial (Finsupp.single i 1) (1 : 𝕜) : MvPolynomial ι 𝕜) = X i := rfl
      rw [this, aeval_X, monWeight_single_nat]
      simpa using hy i
    intro μ
    induction μ using Finsupp.induction_linear with
    | zero => simp
    | add μ ν h2 h3 => exact hadd μ ν h2 h3
    | single i n =>
      induction n with
      | zero => simp
      | succ n ih => rw [Finsupp.single_add]; exact hadd _ _ ih (h1 i)
  have hsum : aeval y p - p = ∑ μ ∈ p.support,
      C (p.coeff μ) * (aeval y (monomial μ (1 : 𝕜)) - monomial μ (1 : 𝕜)) := by
    have h0 : p = ∑ μ ∈ p.support, C (p.coeff μ) * monomial μ (1 : 𝕜) := by
      conv_lhs => rw [p.as_sum]
      exact Finset.sum_congr rfl fun μ _ => by rw [C_mul_monomial, mul_one]
    have h1 : aeval y p = ∑ μ ∈ p.support, C (p.coeff μ) * aeval y (monomial μ (1 : 𝕜)) := by
      conv_lhs => rw [h0]
      rw [map_sum]
      exact Finset.sum_congr rfl fun μ _ => by
        rw [map_mul, aeval_C, algebraMap_eq]
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← h0, ← h1]
  rw [hsum]
  refine Ideal.sum_mem _ fun μ hμ => Ideal.mul_mem_left _ _ (wIdeal_anti v ?_ (hmon μ))
  gcongr
  by_contra h
  exact (MvPolynomial.mem_support_iff.1 hμ) (hp μ (not_le.1 h))

omit [Fintype ι] in
/-- The chain rule for a polynomial substitution. -/
theorem pderiv_aeval_poly {τ : Type*} [Fintype τ] (g : τ → MvPolynomial ι 𝕜) (i : ι)
    (p : MvPolynomial τ 𝕜) :
    pderiv i (aeval g p) = ∑ l, aeval g (pderiv l p) * pderiv i (g l) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, map_add, add_mul,
      Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [pderiv_X_of_ne (Ne.symm hk)]
      · simp
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring

/-- A polynomial is determined up to weight `e` by its derivatives. -/
theorem mem_wIdeal_of_pderiv [Algebra ℝ 𝕜] {v : ι → ℝ≥0} {e : ℝ≥0} {p : MvPolynomial ι 𝕜}
    (h0 : constantCoeff p = 0) (h : ∀ i, pderiv i p ∈ wIdeal 𝕜 v (e - v i)) :
    p ∈ wIdeal 𝕜 v e := by
  classical
  intro m hm
  by_cases hm0 : m = 0
  · rw [hm0, ← constantCoeff_eq, h0]
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hm0 (Finsupp.ext hcon)
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + Finsupp.single i 1 := by
    refine ⟨m - Finsupp.single i 1, ?_⟩
    rw [tsub_add_cancel_of_le]
    rw [Finsupp.single_le_iff]; omega
  rw [monWeight_add_single] at hm
  have h1 := h i m' (lt_tsub_iff_right.2 hm)
  rw [coeff_pderiv] at h1
  have h2 : IsUnit ((m' i : 𝕜) + 1) := by
    have : ((m' i : 𝕜) + 1) = algebraMap ℝ 𝕜 ((m' i : ℝ) + 1) := by simp
    rw [this]
    exact (IsUnit.mk0 _ (by positivity)).map _
  exact (h2.mul_left_eq_zero).1 h1

/-! ### Substitution into a polynomial in two copies of the variables -/

/-- The weight of the second copy of the variables. -/
noncomputable def rWeight (v : ι → ℝ≥0) (ν : (ι ⊕ ι) →₀ ℕ) : ℝ≥0 := ∑ i, (ν (.inr i) : ℝ≥0) * v i

theorem prod_X_mem (v : ι → ℝ≥0) (ν : (ι ⊕ ι) →₀ ℕ) :
    ∏ i, (X i : MvPolynomial ι 𝕜) ^ ν (.inr i) ∈ wIdeal 𝕜 v (rWeight v ν) :=
  prod_mem_wIdeal _ fun i => pow_mem_wIdeal (X_mem_wIdeal v i) _

/-- `Q (σ, X)`. -/
noncomputable def sub₁ (Q : MvPolynomial (ι ⊕ ι) 𝕜) (σ : ι → MvPolynomial ι 𝕜) :
    MvPolynomial ι 𝕜 := aeval (Sum.elim σ X) Q

theorem sub₁_eq (Q : MvPolynomial (ι ⊕ ι) 𝕜) (σ : ι → MvPolynomial ι 𝕜) :
    sub₁ Q σ = ∑ ν ∈ Q.support, C (Q.coeff ν) *
      ((∏ i, σ i ^ ν (.inl i)) * ∏ i, X i ^ ν (.inr i)) := by
  rw [sub₁, aeval_def, eval₂_eq']
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Fintype.prod_sum_type]; rfl

theorem sub₁_mem {v : ι → ℝ≥0} {e : ℝ≥0} {Q : MvPolynomial (ι ⊕ ι) 𝕜}
    (hQ : ∀ ν, Q.coeff ν ≠ 0 → e ≤ rWeight v ν) (σ : ι → MvPolynomial ι 𝕜) :
    sub₁ Q σ ∈ wIdeal 𝕜 v e := by
  rw [sub₁_eq]
  exact Ideal.sum_mem _ fun ν hν => Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _
    (wIdeal_anti v (hQ ν (MvPolynomial.mem_support_iff.1 hν)) (prod_X_mem v ν)))

theorem sub₁_sub_mem {v : ι → ℝ≥0} {e : ℝ≥0} {D : ι → ℝ≥0} {Q : MvPolynomial (ι ⊕ ι) 𝕜}
    (hQ : ∀ ν, Q.coeff ν ≠ 0 → ∀ l, ν (.inl l) ≠ 0 → e ≤ D l + rWeight v ν)
    {σ σ' : ι → MvPolynomial ι 𝕜} (h : ∀ l, σ l - σ' l ∈ wIdeal 𝕜 v (D l)) :
    sub₁ Q σ - sub₁ Q σ' ∈ wIdeal 𝕜 v e := by
  classical
  rw [sub₁_eq, sub₁_eq, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun ν hν => ?_
  rw [← mul_sub, ← sub_mul]
  refine Ideal.mul_mem_left _ _ ?_
  let I : Ideal (MvPolynomial ι 𝕜) := Submodule.comap
    (LinearMap.mulRight (MvPolynomial ι 𝕜) (∏ i, (X i : MvPolynomial ι 𝕜) ^ ν (.inr i)))
    (wIdeal 𝕜 v e)
  change (∏ i, σ i ^ ν (.inl i)) - (∏ i, σ' i ^ ν (.inl i)) ∈ I
  rw [← Ideal.Quotient.eq, map_prod, map_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  by_cases hl : ν (.inl l) = 0
  · simp [hl]
  · rw [map_pow, map_pow]
    congr 1
    rw [Ideal.Quotient.eq]
    change (σ l - σ' l) * _ ∈ wIdeal 𝕜 v e
    exact wIdeal_anti v (hQ ν (MvPolynomial.mem_support_iff.1 hν) l hl)
      (mul_mem_wIdeal (h l) (prod_X_mem v ν))

/-- The conditions on the weights that make the action on potentials close to the identity. -/
structure Gain (v : ι → ℝ≥0) (m : ℝ≥0) (H : MvPolynomial (ι ⊕ ι) 𝕜) : Prop where
  pos : 0 < m
  le : ∀ i, m ≤ v i
  zero : ∀ ν, H.coeff ν ≠ 0 → m ≤ rWeight v ν
  fst : ∀ i ν, (pderiv (.inl i) H).coeff ν ≠ 0 → v i + m ≤ rWeight v ν
  fst' : ∀ i ν, (pderiv (.inl i) H).coeff ν ≠ 0 → ∀ l, ν (.inl l) ≠ 0 → v l + m ≤ rWeight v ν
  snd : ∀ i ν, (pderiv (.inr i) H).coeff ν ≠ 0 → ∀ l, ν (.inl l) ≠ 0 → v l + m ≤ rWeight v ν + v i

/-- The old coordinate `υ = X + ∂_σ H (σ, X)`. -/
noncomputable def ups (H : MvPolynomial (ι ⊕ ι) 𝕜) (σ : ι → MvPolynomial ι 𝕜) (l : ι) :
    MvPolynomial ι 𝕜 := X l + sub₁ (pderiv (.inl l) H) σ

/-- The new potential `f (υ) - σ · υ + σ · X + H (σ, X)`. -/
noncomputable def jetAct (H : MvPolynomial (ι ⊕ ι) 𝕜) (f : MvPolynomial ι 𝕜)
    (σ : ι → MvPolynomial ι 𝕜) : MvPolynomial ι 𝕜 :=
  aeval (ups H σ) f - ∑ l, σ l * ups H σ l + ∑ l, σ l * X l + sub₁ H σ

/-- `σ = ∇f (υ)` up to weight `c`. -/
def IsSol (v : ι → ℝ≥0) (c : ℝ≥0) (H : MvPolynomial (ι ⊕ ι) 𝕜) (f : MvPolynomial ι 𝕜)
    (σ : ι → MvPolynomial ι 𝕜) : Prop :=
  ∀ i, σ i - aeval (ups H σ) (pderiv i f) ∈ wIdeal 𝕜 v c

variable {v : ι → ℝ≥0} {m : ℝ≥0} {H : MvPolynomial (ι ⊕ ι) 𝕜}

theorem ups_sub_X_mem (hH : Gain v m H) (σ : ι → MvPolynomial ι 𝕜) (l : ι) :
    ups H σ l - X l ∈ wIdeal 𝕜 v (v l + m) := by
  rw [ups, add_sub_cancel_left]
  exact sub₁_mem (hH.fst l) σ

theorem ups_mem (hH : Gain v m H) (σ : ι → MvPolynomial ι 𝕜) (l : ι) :
    ups H σ l ∈ wIdeal 𝕜 v (v l) := by
  have := Ideal.add_mem _ (wIdeal_anti v (le_add_of_nonneg_right (by positivity))
    (ups_sub_X_mem hH σ l)) (X_mem_wIdeal (𝕜 := 𝕜) v l)
  simpa using this

theorem ups_sub_ups_mem (hH : Gain v m H) {g : ℝ≥0} {σ σ' : ι → MvPolynomial ι 𝕜}
    (h : ∀ l, σ l - σ' l ∈ wIdeal 𝕜 v (g - v l)) (i : ι) :
    ups H σ i - ups H σ' i ∈ wIdeal 𝕜 v (g + m) := by
  rw [ups, ups, add_sub_add_left_eq_sub]
  refine sub₁_sub_mem (D := fun l => g - v l) (fun ν hν l hl => ?_) h
  calc g + m ≤ (g - v l + v l) + m := by gcongr; exact le_tsub_add
    _ = (g - v l) + (v l + m) := by ring
    _ ≤ _ := by gcongr; exact hH.fst' i ν hν l hl

theorem exists_isSol (hH : Gain v m H) (c : ℝ≥0) (f : MvPolynomial ι 𝕜) :
    ∃ σ, IsSol v c H f σ := by
  let T : (ι → MvPolynomial ι 𝕜) → ι → MvPolynomial ι 𝕜 :=
    fun σ i => aeval (ups H σ) (pderiv i f)
  have key : ∀ n : ℕ, ∀ i, T^[n] 0 i - T^[n + 1] 0 i ∈ wIdeal 𝕜 v (n • m) := by
    intro n
    induction n with
    | zero => intro i; simpa using mem_wIdeal_zero v _
    | succ n ih =>
      intro i
      rw [Function.iterate_succ_apply' T (n + 1), Function.iterate_succ_apply' T n, succ_nsmul]
      rw [Function.iterate_succ_apply' T n] at ih
      exact aeval_sub_mem _ (ups_sub_ups_mem hH
        fun l => wIdeal_anti v tsub_le_self (ih l)) _
  obtain ⟨N, hN⟩ := exists_lt_nsmul hH.pos c
  refine ⟨T^[N] 0, fun i => ?_⟩
  have := wIdeal_anti v hN.le (key N i)
  rwa [Function.iterate_succ_apply' T N] at this

/-- The derivative of the new potential is `σ + ∂_u H (σ, X)`. -/
theorem pderiv_jetAct_mem {c : ℝ≥0} {f : MvPolynomial ι 𝕜} {σ : ι → MvPolynomial ι 𝕜}
    (hσ : IsSol v c H f σ) (i : ι) :
    pderiv i (jetAct H f σ) - (σ i + sub₁ (pderiv (.inr i) H) σ) ∈ wIdeal 𝕜 v c := by
  classical
  have h1 : pderiv i (sub₁ H σ) = ∑ l, sub₁ (pderiv (.inl l) H) σ * pderiv i (σ l)
      + sub₁ (pderiv (.inr i) H) σ := by
    rw [sub₁, pderiv_aeval_poly, Fintype.sum_sum_type]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp [sub₁]
    · intro k _ hk; simp [pderiv_X_of_ne hk]
    · simp
  have h2 : pderiv i (∑ l, σ l * X l) = ∑ l, X l * pderiv i (σ l) + σ i := by
    simp only [map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [pderiv_X_of_ne hk]
    · simp
  have h3 : pderiv i (jetAct H f σ) - (σ i + sub₁ (pderiv (.inr i) H) σ) =
      - ∑ l, (σ l - aeval (ups H σ) (pderiv l f)) * pderiv i (ups H σ l) := by
    rw [jetAct, map_add, map_add, map_sub, h1, h2, pderiv_aeval_poly, map_sum]
    simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, sub_mul,
      Finset.sum_sub_distrib]
    have h4 : ∑ l, ups H σ l * pderiv i (σ l) =
        ∑ l, X l * pderiv i (σ l) + ∑ l, sub₁ (pderiv (.inl l) H) σ * pderiv i (σ l) := by
      simp only [ups, add_mul, Finset.sum_add_distrib]
    rw [h4]; ring
  rw [h3]
  exact neg_mem (Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (hσ l))

theorem constantCoeff_jetAct (hH : Gain v m H) (f : MvPolynomial ι 𝕜)
    (σ : ι → MvPolynomial ι 𝕜) : constantCoeff (jetAct H f σ) = constantCoeff f := by
  have hu0 : ∀ l, constantCoeff (ups H σ l) = 0 := fun l =>
    constantCoeff_eq_zero_of_mem (hH.pos.trans_le (hH.le l)) (ups_mem hH σ l)
  have hs0 : constantCoeff (sub₁ H σ) = 0 :=
    constantCoeff_eq_zero_of_mem hH.pos (sub₁_mem hH.zero σ)
  have ha0 : ∀ p : MvPolynomial ι 𝕜, constantCoeff (aeval (ups H σ) p) = constantCoeff p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C z => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, aeval_X, hu0, constantCoeff_X, mul_zero]
  simp [jetAct, hu0, hs0, ha0]

/-- **First variation.** If two potentials differ by terms of weight at least `e`, then the
action changes the difference only by terms of weight at least `e + m`. -/
theorem jetAct_sub_mem [Algebra ℝ 𝕜] (hH : Gain v m H) {c e : ℝ≥0} (hec : e ≤ c)
    {f f' : MvPolynomial ι 𝕜} {σ σ' : ι → MvPolynomial ι 𝕜} (hσ : IsSol v c H f σ)
    (hσ' : IsSol v c H f' σ') (hf : f - f' ∈ wIdeal 𝕜 v e) :
    jetAct H f σ - jetAct H f' σ' - (f - f') ∈ wIdeal 𝕜 v (min c (e + m)) := by
  classical
  have hE : ∀ i, aeval (ups H σ) (pderiv i (f - f')) ∈ wIdeal 𝕜 v (e - v i) := fun i =>
    aeval_mem_wIdeal (pderiv_mem_wIdeal hf i) (ups_mem hH σ)
  have hsplit : ∀ i, σ i - σ' i = (σ i - aeval (ups H σ) (pderiv i f))
      - (σ' i - aeval (ups H σ') (pderiv i f')) + aeval (ups H σ) (pderiv i (f - f'))
      + (aeval (ups H σ) (pderiv i f') - aeval (ups H σ') (pderiv i f')) := by
    intro i; rw [map_sub, map_sub]; ring
  -- the first estimate, by iteration
  have hiter : ∀ n : ℕ, ∀ i, σ i - σ' i ∈ wIdeal 𝕜 v (min e (n • m) - v i) := by
    intro n
    induction n with
    | zero => intro i; simpa using mem_wIdeal_zero v _
    | succ n ih =>
      intro i
      rw [hsplit i]
      refine Ideal.add_mem _ (Ideal.add_mem _ (Ideal.sub_mem _ ?_ ?_) ?_) ?_
      · exact wIdeal_anti v (tsub_le_self.trans ((min_le_left _ _).trans hec)) (hσ i)
      · exact wIdeal_anti v (tsub_le_self.trans ((min_le_left _ _).trans hec)) (hσ' i)
      · exact wIdeal_anti v (tsub_le_tsub_right (min_le_left _ _) _) (hE i)
      · refine wIdeal_anti v (tsub_le_self.trans ?_)
          (aeval_sub_mem _ (ups_sub_ups_mem hH ih) (pderiv i f'))
        rw [← min_add_add_right, succ_nsmul]
        exact min_le_min_right _ (le_add_of_nonneg_right (by positivity))
  have hδ : ∀ i, σ i - σ' i ∈ wIdeal 𝕜 v (e - v i) := by
    obtain ⟨N, hN⟩ := exists_lt_nsmul hH.pos e
    intro i
    have := hiter N i
    rwa [min_eq_left hN.le] at this
  have hυ := fun i => aeval_sub_mem (𝕜 := 𝕜) _ (ups_sub_ups_mem hH hδ) (pderiv i f')
  -- the difference of the `σ` up to higher weight
  have hδ' : ∀ i, σ i - σ' i - pderiv i (f - f') ∈ wIdeal 𝕜 v (min c (e + m) - v i) := by
    intro i
    have h1 : σ i - σ' i - pderiv i (f - f') = (σ i - aeval (ups H σ) (pderiv i f))
      - (σ' i - aeval (ups H σ') (pderiv i f'))
      + (aeval (ups H σ) (pderiv i (f - f')) - pderiv i (f - f'))
      + (aeval (ups H σ) (pderiv i f') - aeval (ups H σ') (pderiv i f')) := by
        rw [hsplit i]; ring
    rw [h1]
    refine Ideal.add_mem _ (Ideal.add_mem _ (Ideal.sub_mem _ ?_ ?_) ?_) ?_
    · exact wIdeal_anti v (tsub_le_self.trans (min_le_left _ _)) (hσ i)
    · exact wIdeal_anti v (tsub_le_self.trans (min_le_left _ _)) (hσ' i)
    · refine wIdeal_anti v ?_ (aeval_sub_self_mem_wIdeal (pderiv_mem_wIdeal hf i)
        (ups_sub_X_mem hH σ))
      refine (tsub_le_tsub_right (min_le_right _ _) _).trans ?_
      rw [tsub_le_iff_right]
      calc e + m ≤ (e - v i + v i) + m := by gcongr; exact le_tsub_add
        _ = _ := by ring
    · exact wIdeal_anti v (tsub_le_self.trans (min_le_right _ _)) (hυ i)
  have hc0 : constantCoeff (jetAct H f σ - jetAct H f' σ' - (f - f')) = 0 := by
    rw [map_sub, map_sub, map_sub, constantCoeff_jetAct hH, constantCoeff_jetAct hH, sub_self]
  refine mem_wIdeal_of_pderiv hc0 fun i => ?_
  have h1 : pderiv i (jetAct H f σ - jetAct H f' σ' - (f - f')) =
      (pderiv i (jetAct H f σ) - (σ i + sub₁ (pderiv (.inr i) H) σ))
      - (pderiv i (jetAct H f' σ') - (σ' i + sub₁ (pderiv (.inr i) H) σ'))
      + (σ i - σ' i - pderiv i (f - f'))
      + (sub₁ (pderiv (.inr i) H) σ - sub₁ (pderiv (.inr i) H) σ') := by
    rw [map_sub, map_sub]; ring
  rw [h1]
  refine Ideal.add_mem _ (Ideal.add_mem _ (Ideal.sub_mem _ ?_ ?_) (hδ' i)) ?_
  · exact wIdeal_anti v (tsub_le_self.trans (min_le_left _ _)) (pderiv_jetAct_mem hσ i)
  · exact wIdeal_anti v (tsub_le_self.trans (min_le_left _ _)) (pderiv_jetAct_mem hσ' i)
  · refine wIdeal_anti v (tsub_le_tsub_right (min_le_right _ _) _)
      (sub₁_sub_mem (D := fun l => e - v l) (fun ν hν l hl => ?_) hδ)
    rw [tsub_le_iff_right]
    calc e + m ≤ (e - v l + v l) + m := by gcongr; exact le_tsub_add
      _ = (e - v l) + (v l + m) := by ring
      _ ≤ (e - v l) + (rWeight v ν + v i) := add_le_add le_rfl (hH.snd i ν hν l hl)
      _ = _ := by ring

/-- **Solution of the recurrence.** Let `S` be an endomorphism of the coefficient ring that has the
summation operator `Σ` as a right inverse of `S - 1`. For every initial potential there is a
potential `g` over the ring with `S g` equal to the action on `g`, up to weight `c`. -/
theorem exists_jet_sequence [Algebra ℝ 𝕜] (hH : Gain v m H) (S : 𝕜 →+* 𝕜) (Sig : 𝕜 → 𝕜)
    (hSig0 : Sig 0 = 0) (hSig : ∀ x, S (Sig x) = Sig x + x) (ev : 𝕜 →+* ℝ)
        (hev : ∀ x, ev (Sig x) = 0)
    (inc : ℝ →+* 𝕜) (hinc : ∀ x, ev (inc x) = x) (c : ℝ≥0) (F : MvPolynomial ι ℝ)
    (hF : constantCoeff F = 0) :
    ∃ (g : MvPolynomial ι 𝕜) (σ : ι → MvPolynomial ι 𝕜), map ev g = F ∧ constantCoeff g = 0 ∧
      IsSol v c H g σ ∧ map S g - jetAct H g σ ∈ wIdeal 𝕜 v c := by
  classical
  have key : ∀ n : ℕ, ∃ (g : MvPolynomial ι 𝕜) (σ : ι → MvPolynomial ι 𝕜), map ev g = F ∧
      constantCoeff g = 0 ∧ IsSol v c H g σ ∧
      map S g - jetAct H g σ ∈ wIdeal 𝕜 v (min c (n • m)) := by
    intro n
    induction n with
    | zero =>
      obtain ⟨σ, hσ⟩ := exists_isSol hH c (map inc F)
      refine ⟨map inc F, σ, ?_, ?_, hσ, by simpa using mem_wIdeal_zero v _⟩
      · rw [map_map]
        have : ev.comp inc = RingHom.id ℝ := RingHom.ext hinc
        rw [this, map_id]
      · rw [constantCoeff_map, hF, map_zero]
    | succ n ih =>
      obtain ⟨g, σ, h1, h2, h3, h4⟩ := ih
      set ρ := map S g - jetAct H g σ with hρ
      let q : MvPolynomial ι 𝕜 := ∑ μ ∈ ρ.support, monomial μ (Sig (ρ.coeff μ))
      have hq : ∀ μ, q.coeff μ = Sig (ρ.coeff μ) := by
        intro μ
        rw [coeff_sum]
        simp only [coeff_monomial]
        rw [Finset.sum_ite_eq]
        split_ifs with hμ
        · rfl
        · rw [notMem_support_iff.1 hμ, hSig0]
      have hSq : map S q = q + ρ := by
        ext μ; rw [coeff_map, hq, hSig]; simp [hq]
      have hevq : map ev q = 0 := by
        ext μ; rw [coeff_map, hq, hev]; rfl
      have hqm : q ∈ wIdeal 𝕜 v (min c (n • m)) := by
        intro μ hμ; rw [hq, h4 μ hμ, hSig0]
      have hρ0 : constantCoeff ρ = 0 := by
        rw [hρ, map_sub, constantCoeff_map, h2, map_zero, constantCoeff_jetAct hH, h2, sub_zero]
      obtain ⟨σ', hσ'⟩ := exists_isSol hH c (g - q)
      refine ⟨g - q, σ', ?_, ?_, hσ', ?_⟩
      · rw [map_sub, h1, hevq, sub_zero]
      · rw [map_sub, h2, constantCoeff_eq, hq, ← constantCoeff_eq, hρ0, hSig0, sub_zero]
      · have h5 := jetAct_sub_mem hH (min_le_left _ _) h3 hσ' (f := g) (f' := g - q)
          (by simpa using hqm)
        have h6 : map S (g - q) - jetAct H (g - q) σ' =
            jetAct H g σ - jetAct H (g - q) σ' - (g - (g - q)) := by
          rw [map_sub, hSq, hρ]; ring
        rw [h6]
        refine wIdeal_anti v ?_ h5
        rw [← min_add_add_right, succ_nsmul]
        exact le_min (min_le_left _ _) (le_min ((min_le_left _ _).trans
          (le_add_of_nonneg_right hH.pos.le)) ((min_le_right _ _).trans_eq (by rw [nsmul_eq_mul])))
  obtain ⟨N, hN⟩ := exists_lt_nsmul hH.pos c
  obtain ⟨g, σ, h1, h2, h3, h4⟩ := key N
  exact ⟨g, σ, h1, h2, h3, by rwa [min_eq_left hN.le] at h4⟩

end ContactRigidity
