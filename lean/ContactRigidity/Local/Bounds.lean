-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Local.JetAction
public import ContactRigidity.Local.RealUnitSeq

/-!
# Estimates for polynomials on balls

Polynomials over the ring of sequences are bounded and Lipschitz on the unit ball with constants of
polynomial growth. Polynomials in which every monomial contains a variable of a given kind are
small if these variables are small.
-/

@[expose] public section

open MvPolynomial Filter Topology
open scoped NNReal

namespace ContactRigidity

/-! ### Polynomial growth -/

theorem growth_mono {C C' : ℝ} {m m' : ℕ} (hC : 0 ≤ C) (h : C ≤ C') (hm : m ≤ m') (k : ℕ) :
    C * (1 + (k : ℝ)) ^ m ≤ C' * (1 + (k : ℝ)) ^ m' := by
  have h1 : (1 : ℝ) ≤ 1 + k := le_add_of_nonneg_right (Nat.cast_nonneg k)
  exact mul_le_mul h (pow_le_pow_right₀ h1 hm) (by positivity) (hC.trans h)

theorem growth_mono_index {C : ℝ} (m : ℕ) (hC : 0 ≤ C) {j k : ℕ} (h : j ≤ k) :
    C * (1 + (j : ℝ)) ^ m ≤ C * (1 + (k : ℝ)) ^ m := by
  have : (j : ℝ) ≤ k := by exact_mod_cast h
  gcongr

theorem one_le_growth {C : ℝ} (hC : 1 ≤ C) (m k : ℕ) : 1 ≤ C * (1 + (k : ℝ)) ^ m := by
  have h1 : (1 : ℝ) ≤ 1 + k := le_add_of_nonneg_right (Nat.cast_nonneg k)
  exact one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ h1)

/-- Finitely many polynomial bounds have a common one. -/
theorem exists_common_growth {α : Type*} [Finite α] {p : α → ℕ → ℝ → Prop}
    (hmono : ∀ a k x y, x ≤ y → p a k x → p a k y)
    (h : ∀ a, ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ k, p a k (C * (1 + (k : ℝ)) ^ m)) :
    ∃ (C : ℝ) (m : ℕ), 1 ≤ C ∧ ∀ a k, p a k (C * (1 + (k : ℝ)) ^ m) := by
  classical
  have := Fintype.ofFinite α
  choose C m hC hp using h
  refine ⟨1 + ∑ a, C a, ∑ a, m a, le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => hC a),
    fun a k => hmono a k _ _ (growth_mono (hC a) ?_ ?_ k) (hp a k)⟩
  · have := Finset.single_le_sum (fun a _ => hC a) (Finset.mem_univ a)
    linarith
  · exact Finset.single_le_sum (fun a _ => Nat.zero_le (m a)) (Finset.mem_univ a)

/-- Polynomial growth is weaker than exponential decay. -/
theorem tendsto_growth_mul_pow (C : ℝ) (m : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun k : ℕ => C * (1 + (k : ℝ)) ^ m * r ^ k) atTop (𝓝 0) := by
  rcases hr0.eq_or_lt with h | h
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [← h, zero_pow hk.ne', mul_zero]
  · have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one m
      (by rwa [abs_of_nonneg hr0] : |r| < 1)
    have h2 := ((tendsto_add_atTop_iff_nat 1).2 h1).const_mul (C / r)
    rw [mul_zero] at h2
    refine h2.congr fun k => ?_
    rw [pow_succ]; push_cast; field_simp; ring

theorem exists_growth_mul_pow_le (C : ℝ) (m : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ K, 0 ≤ K ∧ ∀ k : ℕ, C * (1 + (k : ℝ)) ^ m * r ^ k ≤ K := by
  obtain ⟨K, hK⟩ := (tendsto_growth_mul_pow C m hr0 hr1).bddAbove_range
  exact ⟨max K 0, le_max_right _ _, fun k => (hK ⟨k, rfl⟩).trans (le_max_left _ _)⟩

/-! ### Bounds and Lipschitz estimates -/

variable {τ : Type*} [Fintype τ]

theorem norm_apply_le {x : τ → ℝ} {R : ℝ} (hx : ‖x‖ ≤ R) (a : τ) : |x a| ≤ R :=
  (norm_le_pi_norm x a).trans hx

/-- A polynomial over the ring of sequences on the unit ball. -/
theorem exists_growth_poly (p : MvPolynomial τ RSeq) :
    ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ k, ∀ x y : τ → ℝ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      |eval x (map (evS k) p)| ≤ C * (1 + (k : ℝ)) ^ m ∧
      |eval x (map (evS k) p) - eval y (map (evS k) p)| ≤ C * (1 + (k : ℝ)) ^ m * ‖x - y‖ := by
  induction p using MvPolynomial.induction_on with
  | C z =>
    obtain ⟨C, m, hC, h⟩ := exists_bound_rSeq z
    refine ⟨C, m, hC, fun k x y _ _ => ⟨by simpa using h k, ?_⟩⟩
    simp only [map_C, eval_C, sub_self, abs_zero]
    positivity
  | add p q hp hq =>
    obtain ⟨C, m, hC, h⟩ := hp
    obtain ⟨C', m', hC', h'⟩ := hq
    refine ⟨C + C', m + m', by positivity, fun k x y hx hy => ?_⟩
    have h1 := growth_mono hC (le_refl C) (Nat.le_add_right m m') k
    have h2 := growth_mono hC' (le_refl C') (Nat.le_add_left m' m) k
    obtain ⟨a1, a2⟩ := h k x y hx hy
    obtain ⟨b1, b2⟩ := h' k x y hx hy
    simp only [map_add, add_mul]
    refine ⟨(abs_add_le _ _).trans (add_le_add (a1.trans h1) (b1.trans h2)), ?_⟩
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (a2.trans (by gcongr)) (b2.trans (by gcongr)))
  | mul_X p i hp =>
    obtain ⟨C, m, hC, h⟩ := hp
    refine ⟨2 * C, m, by positivity, fun k x y hx hy => ?_⟩
    obtain ⟨a1, a2⟩ := h k x y hx hy
    obtain ⟨b1, _⟩ := h k y x hy hx
    simp only [map_mul, map_X, eval_X]
    set K := C * (1 + (k : ℝ)) ^ m
    have hK : 0 ≤ K := by positivity
    have hK2 : 2 * C * (1 + (k : ℝ)) ^ m = 2 * K := by ring
    rw [hK2]
    have hxi := norm_apply_le hx i
    have hyi := norm_apply_le hy i
    have hxy : |x i - y i| ≤ ‖x - y‖ := norm_le_pi_norm (x - y) i
    constructor
    · rw [abs_mul]
      calc _ ≤ K * 1 := mul_le_mul a1 hxi (abs_nonneg _) hK
        _ ≤ _ := by linarith
    · have e1 : eval x (map (evS k) p) * x i - eval y (map (evS k) p) * y i =
          (eval x (map (evS k) p) - eval y (map (evS k) p)) * x i +
          eval y (map (evS k) p) * (x i - y i) := by ring
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have e2 : |eval x (map (evS k) p) - eval y (map (evS k) p)| * |x i| ≤ K * ‖x - y‖ * 1 :=
        mul_le_mul a2 hxi (abs_nonneg _) (by positivity)
      have e3 : |eval y (map (evS k) p)| * |x i - y i| ≤ K * ‖x - y‖ :=
        mul_le_mul b1 hxy (abs_nonneg _) hK
      linarith

omit [Fintype τ] in
/-- A real polynomial on a ball. -/
theorem exists_lipschitz_poly [Fintype τ] (p : MvPolynomial τ ℝ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C, 0 ≤ C ∧ ∀ x y : τ → ℝ, ‖x‖ ≤ R → ‖y‖ ≤ R →
      |eval x p| ≤ C ∧ |eval x p - eval y p| ≤ C * ‖x - y‖ := by
  induction p using MvPolynomial.induction_on with
  | C z =>
    refine ⟨|z|, abs_nonneg z, fun x y _ _ => ⟨by simp, ?_⟩⟩
    simp only [eval_C, sub_self, abs_zero]
    positivity
  | add p q hp hq =>
    obtain ⟨C, hC, h⟩ := hp
    obtain ⟨C', hC', h'⟩ := hq
    refine ⟨C + C', by positivity, fun x y hx hy => ?_⟩
    obtain ⟨a1, a2⟩ := h x y hx hy
    obtain ⟨b1, b2⟩ := h' x y hx hy
    simp only [map_add, add_mul]
    refine ⟨(abs_add_le _ _).trans (add_le_add a1 b1), ?_⟩
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add a2 b2)
  | mul_X p i hp =>
    obtain ⟨C, hC, h⟩ := hp
    refine ⟨C * R + C, by positivity, fun x y hx hy => ?_⟩
    obtain ⟨a1, a2⟩ := h x y hx hy
    obtain ⟨b1, _⟩ := h y x hy hx
    simp only [map_mul, eval_X]
    have hxi := norm_apply_le hx i
    have hyi := norm_apply_le hy i
    have hxy : |x i - y i| ≤ ‖x - y‖ := norm_le_pi_norm (x - y) i
    constructor
    · rw [abs_mul]
      calc _ ≤ C * R := mul_le_mul a1 hxi (abs_nonneg _) hC
        _ ≤ _ := by linarith
    · have e1 : eval x p * x i - eval y p * y i =
          (eval x p - eval y p) * x i + eval y p * (x i - y i) := by ring
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have e2 : |eval x p - eval y p| * |x i| ≤ C * ‖x - y‖ * R :=
        mul_le_mul a2 hxi (abs_nonneg _) (by positivity)
      have e3 : |eval y p| * |x i - y i| ≤ C * ‖x - y‖ :=
        mul_le_mul b1 hxy (abs_nonneg _) hC
      linarith

/-- A product of powers in the ball of radius `t ≤ 1`. -/
theorem abs_prod_pow_le {x : τ → ℝ} {t : ℝ} (hx : ∀ i, |x i| ≤ t) (n : τ → ℕ) :
    |∏ i, x i ^ n i| ≤ t ^ ∑ i, n i := by
  rw [Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hx i) _

/-- A polynomial of high weight is small near zero. -/
theorem exists_growth_high {v : τ → ℝ≥0} {c vm : ℝ≥0} (hvm : ∀ i, v i ≤ vm) (hvm0 : 0 < vm) {M : ℕ}
    (hM : M * vm ≤ c) {p : MvPolynomial τ RSeq} (hp : p ∈ wIdeal RSeq v c) :
    ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ k, ∀ x : τ → ℝ, ‖x‖ ≤ 1 →
      |eval x (map (evS k) p)| ≤ C * (1 + (k : ℝ)) ^ m * ‖x‖ ^ M := by
  classical
  obtain ⟨C, m, hC, h⟩ := exists_common_growth (α := p.support)
    (p := fun μ k z => |evS k (p.coeff μ.1)| ≤ z) (fun _ _ _ _ h1 h2 => h2.trans h1)
    (fun μ => exists_bound_rSeq (p.coeff μ.1))
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  refine ⟨p.support.card * C, m, by positivity, fun k x hx => ?_⟩
  rw [eval_map, eval₂_eq']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ μ ∈ p.support, |evS k (p.coeff μ) * ∏ i, x i ^ μ i| ≤
      C * (1 + (k : ℝ)) ^ m * ‖x‖ ^ M := by
    intro μ hμ
    rw [abs_mul]
    refine mul_le_mul (h ⟨μ, hμ⟩ k) ?_ (abs_nonneg _) (by positivity)
    refine (abs_prod_pow_le (fun i => norm_le_pi_norm x i) _).trans ?_
    refine pow_le_pow_of_le_one (norm_nonneg _) hx ?_
    have h1 : c ≤ monWeight v μ := by
      by_contra hcon
      exact (MvPolynomial.mem_support_iff.1 hμ) (hp μ (not_le.1 hcon))
    have h2 : monWeight v μ ≤ (∑ i, μ i : ℕ) * vm := by
      rw [monWeight]; push_cast; rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => by gcongr; exact hvm i
    have h3 : (M : ℝ≥0) * vm ≤ (∑ i, μ i : ℕ) * vm := hM.trans (h1.trans h2)
    exact_mod_cast le_of_mul_le_mul_right h3 hvm0
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Every monomial has degree at least two and contains a variable of the kind `q`. -/
theorem exists_small_poly (p : MvPolynomial τ ℝ) (q : τ → Prop)
    (hp : ∀ ν, p.coeff ν ≠ 0 → 2 ≤ ∑ a, ν a ∧ ∃ a, q a ∧ ν a ≠ 0) :
    ∃ C, 0 ≤ C ∧ ∀ (x : τ → ℝ) (β : ℝ), ‖x‖ ≤ 1 → (∀ a, q a → |x a| ≤ β) →
      |eval x p| ≤ C * ‖x‖ * β := by
  classical
  refine ⟨∑ ν ∈ p.support, |p.coeff ν|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun x β hx hβ => ?_⟩
  rw [eval_eq', mul_assoc, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν hν => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  obtain ⟨h2, a, ha, hνa⟩ := hp ν (MvPolynomial.mem_support_iff.1 hν)
  have h3 : ∏ i, x i ^ ν i = x a * ∏ i, x i ^ (if i = a then ν a - 1 else ν i) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
      ← Finset.mul_prod_erase Finset.univ (fun i => x i ^ (if i = a then ν a - 1 else ν i))
        (Finset.mem_univ a), ← mul_assoc]
    congr 1
    · rw [ite_eq_left rfl, ← pow_succ']; congr 1; omega
    · refine Finset.prod_congr rfl fun i hi => ?_
      rw [ite_eq_right (Finset.ne_of_mem_erase hi)]
  have h4 : 1 ≤ ∑ i, (if i = a then ν a - 1 else ν i) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h2 ⊢
    rw [ite_eq_left rfl]
    have : ∑ i ∈ Finset.univ.erase a, (if i = a then ν a - 1 else ν i) =
        ∑ i ∈ Finset.univ.erase a, ν i := Finset.sum_congr rfl fun i hi => by
      rw [ite_eq_right (Finset.ne_of_mem_erase hi)]
    omega
  rw [h3, abs_mul, mul_comm ‖x‖]
  refine mul_le_mul (hβ a ha) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hβ a ha))
  refine (abs_prod_pow_le (fun i => norm_le_pi_norm x i) _).trans ?_
  simpa using pow_le_pow_of_le_one (norm_nonneg x) hx h4

variable {ι : Type*} [Fintype ι]

theorem norm_sum_elim_le {s u : ι → ℝ} {R : ℝ} (hR : 0 ≤ R) (hs : ‖s‖ ≤ R) (hu : ‖u‖ ≤ R) :
    ‖(Sum.elim s u : ι ⊕ ι → ℝ)‖ ≤ R := by
  rw [pi_norm_le_iff_of_nonneg hR]
  rintro (i | i)
  · exact norm_apply_le hs i
  · exact norm_apply_le hu i

theorem norm_sum_elim_sub_left (s s' u : ι → ℝ) :
    ‖(Sum.elim s u - Sum.elim s' u : ι ⊕ ι → ℝ)‖ ≤ ‖s - s'‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  rintro (i | i)
  · exact norm_le_pi_norm (s - s') i
  · simp

/-- If every monomial contains a variable of the second copy, then the Lipschitz constant in the
first copy is small together with the second argument. -/
theorem exists_lipschitz_mul (p : MvPolynomial (ι ⊕ ι) ℝ)
    (hp : ∀ ν, p.coeff ν ≠ 0 → ∃ i, ν (.inr i) ≠ 0) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C, 0 ≤ C ∧ ∀ s s' u : ι → ℝ, ‖s‖ ≤ R → ‖s'‖ ≤ R → ‖u‖ ≤ R →
      |eval (Sum.elim s u) p - eval (Sum.elim s' u) p| ≤ C * ‖u‖ * ‖s - s'‖ := by
  classical
  have hmem : p ∈ Ideal.span ((X : ι ⊕ ι → MvPolynomial (ι ⊕ ι) ℝ) '' Set.range Sum.inr) := by
    rw [mem_ideal_span_X_image]
    intro ν hν
    obtain ⟨i, hi⟩ := hp ν (MvPolynomial.mem_support_iff.1 hν)
    exact ⟨.inr i, ⟨i, rfl⟩, hi⟩
  have key : ∃ C, 0 ≤ C ∧ ∀ s s' u : ι → ℝ, ‖s‖ ≤ R → ‖s'‖ ≤ R → ‖u‖ ≤ R →
      |eval (Sum.elim s u) p| ≤ C * ‖u‖ ∧
      |eval (Sum.elim s u) p - eval (Sum.elim s' u) p| ≤ C * ‖u‖ * ‖s - s'‖ := by
    clear hp
    induction hmem using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hx
      refine ⟨1, zero_le_one, fun s s' u _ _ _ => ⟨?_, ?_⟩⟩
      · simpa using norm_le_pi_norm u i
      · simp only [eval_X, Sum.elim_inr, sub_self, abs_zero]; positivity
    | zero => exact ⟨0, le_rfl, fun s s' u _ _ _ => by simp⟩
    | add p q _ _ hp hq =>
      obtain ⟨C, hC, h⟩ := hp
      obtain ⟨C', hC', h'⟩ := hq
      refine ⟨C + C', by positivity, fun s s' u hs hs' hu => ?_⟩
      obtain ⟨a1, a2⟩ := h s s' u hs hs' hu
      obtain ⟨b1, b2⟩ := h' s s' u hs hs' hu
      simp only [map_add, add_mul]
      refine ⟨(abs_add_le _ _).trans (add_le_add a1 b1), ?_⟩
      rw [add_sub_add_comm]
      exact (abs_add_le _ _).trans (add_le_add a2 b2)
    | smul a q _ hq =>
      obtain ⟨C, hC, h⟩ := hq
      obtain ⟨C', hC', h'⟩ := exists_lipschitz_poly a R hR
      refine ⟨2 * (C' * C), by positivity, fun s s' u hs hs' hu => ?_⟩
      obtain ⟨a1, a2⟩ := h s s' u hs hs' hu
      obtain ⟨b1, _⟩ := h s' s u hs' hs hu
      obtain ⟨c1, c2⟩ := h' (Sum.elim s u) (Sum.elim s' u) (norm_sum_elim_le hR hs hu)
        (norm_sum_elim_le hR hs' hu)
      have c3 := c2.trans (mul_le_mul_of_nonneg_left (norm_sum_elim_sub_left s s' u) hC')
      simp only [smul_eq_mul, map_mul]
      constructor
      · rw [abs_mul]
        have := mul_le_mul c1 a1 (abs_nonneg _) hC'
        have h0 : 0 ≤ C' * (C * ‖u‖) := by positivity
        linarith
      · have e1 : eval (Sum.elim s u) a * eval (Sum.elim s u) q -
            eval (Sum.elim s' u) a * eval (Sum.elim s' u) q =
            eval (Sum.elim s u) a * (eval (Sum.elim s u) q - eval (Sum.elim s' u) q) +
            (eval (Sum.elim s u) a - eval (Sum.elim s' u) a) * eval (Sum.elim s' u) q := by ring
        rw [e1]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have e2 := mul_le_mul c1 a2 (abs_nonneg _) hC'
        have e3 := mul_le_mul c3 b1 (abs_nonneg _) (by positivity)
        calc _ ≤ _ := add_le_add e2 e3
          _ = _ := by ring
  obtain ⟨C, hC, h⟩ := key
  exact ⟨C, hC, fun s s' u hs hs' hu => (h s s' u hs hs' hu).2⟩

end ContactRigidity
