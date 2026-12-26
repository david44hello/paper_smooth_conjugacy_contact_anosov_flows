-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Local.Decay
public import ContactRigidity.Local.BoundaryValue

/-!
# Existence of linking orbits

An orbit of length `k` that starts on an unstable plaque and ends on a stable plaque is a fixed
point of a map on sequences. On sequences with the expected exponential decay this map is a
contraction for a distance with exponential weights, if `k` is large. -/

@[expose] public section

open MvPolynomial Filter Topology
open scoped NNReal

namespace ContactRigidity

/-! ### Small Lipschitz constants -/

/-- A polynomial without terms of degree less than two has a small Lipschitz constant near zero. -/
theorem exists_lipschitz_small {τ : Type*} [Fintype τ] (p : MvPolynomial τ ℝ)
    (hp : ∀ ν, p.coeff ν ≠ 0 → 2 ≤ ∑ a, ν a) :
    ∃ C, 0 ≤ C ∧ ∀ (r : ℝ) (x y : τ → ℝ), r ≤ 1 → ‖x‖ ≤ r → ‖y‖ ≤ r →
      |eval x p - eval y p| ≤ C * r * ‖x - y‖ := by
  classical
  have hmem : p ∈ idealOfVars τ ℝ * idealOfVars τ ℝ := by
    rw [← pow_two, mem_pow_idealOfVars_iff]
    intro ν hν
    rw [Finsupp.degree_eq_sum]
    exact hp ν (MvPolynomial.mem_support_iff.1 hν)
  have hone : ∀ q ∈ idealOfVars τ ℝ, ∃ C, 0 ≤ C ∧ ∀ (r : ℝ) (x y : τ → ℝ), r ≤ 1 → ‖x‖ ≤ r →
      ‖y‖ ≤ r → |eval x q| ≤ C * r ∧ |eval x q - eval y q| ≤ C * ‖x - y‖ := by
    intro q hq
    obtain ⟨C, hC, h⟩ := exists_lipschitz_poly q 1 zero_le_one
    refine ⟨C, hC, fun r x y hr hx hy => ⟨?_, (h x y (hx.trans hr) (hy.trans hr)).2⟩⟩
    have h0 : eval (0 : τ → ℝ) q = 0 := by
      have h1 : q ∈ idealOfVars τ ℝ ^ 1 := by rwa [pow_one]
      rw [mem_pow_idealOfVars_iff'] at h1
      have h2 := h1 0 (by simp)
      rw [← constantCoeff_eq] at h2
      rw [← h2, constantCoeff_eq, eval_eq']
      rw [Finset.sum_eq_single 0]
      · simp
      · intro ν _ hν
        obtain ⟨a, ha⟩ : ∃ a, ν a ≠ 0 := by
          by_contra hcon; push Not at hcon; exact hν (Finsupp.ext hcon)
        rw [Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha]), mul_zero]
      · intro h3; rw [notMem_support_iff.1 h3, zero_mul]
    have h3 := (h x 0 (hx.trans hr) (by simp)).2
    rw [h0, sub_zero, sub_zero] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left hx hC)
  clear hp
  induction hmem using Submodule.mul_induction_on' with
  | mem_mul_mem a ha b hb =>
    obtain ⟨C, hC, h⟩ := hone a ha
    obtain ⟨C', hC', h'⟩ := hone b hb
    refine ⟨2 * (C * C'), by positivity, fun r x y hr hx hy => ?_⟩
    have hr0 : 0 ≤ r := (norm_nonneg _).trans hx
    obtain ⟨a1, a2⟩ := h r x y hr hx hy
    obtain ⟨b1, b2⟩ := h' r x y hr hx hy
    obtain ⟨b3, _⟩ := h' r y x hr hy hx
    have e1 : eval x (a * b) - eval y (a * b) =
        eval x a * (eval x b - eval y b) + (eval x a - eval y a) * eval y b := by
      rw [map_mul, map_mul]; ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc _ ≤ C * r * (C' * ‖x - y‖) + C * ‖x - y‖ * (C' * r) :=
          add_le_add (mul_le_mul a1 b2 (abs_nonneg _) (by positivity))
            (mul_le_mul a2 b3 (abs_nonneg _) (by positivity))
      _ = _ := by ring
  | add a _ b _ ha hb =>
    obtain ⟨C, hC, h⟩ := ha
    obtain ⟨C', hC', h'⟩ := hb
    refine ⟨C + C', by positivity, fun r x y hr hx hy => ?_⟩
    rw [map_add, map_add, add_sub_add_comm]
    refine (abs_add_le _ _).trans ((add_le_add (h r x y hr hx hy) (h' r x y hr hx hy)).trans ?_)
    exact le_of_eq (by ring)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem norm_sum_elim_sub_right (s u u' : ι → ℝ) :
    ‖(Sum.elim s u - Sum.elim s u' : ι ⊕ ι → ℝ)‖ ≤ ‖u - u'‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  rintro (i | i)
  · simp
  · exact norm_le_pi_norm (u - u') i

omit [DecidableEq ι] in
/-- The mirror image of `exists_lipschitz_mul`. -/
theorem exists_lipschitz_mul' (p : MvPolynomial (ι ⊕ ι) ℝ)
    (hp : ∀ ν, p.coeff ν ≠ 0 → ∃ i, ν (.inl i) ≠ 0) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C, 0 ≤ C ∧ ∀ s u u' : ι → ℝ, ‖s‖ ≤ R → ‖u‖ ≤ R → ‖u'‖ ≤ R →
      |eval (Sum.elim s u) p - eval (Sum.elim s u') p| ≤ C * ‖s‖ * ‖u - u'‖ := by
  classical
  obtain ⟨C, hC, h⟩ := exists_lipschitz_mul (rename Sum.swap p) (fun ν hν => by
    obtain ⟨μ, rfl, hμ⟩ := coeff_rename_ne_zero _ _ _ hν
    obtain ⟨i, hi⟩ := hp μ hμ
    refine ⟨i, ?_⟩
    have : (Finsupp.mapDomain Sum.swap μ) (Sum.swap (.inl i)) = μ (.inl i) :=
      Finsupp.mapDomain_apply_of_injective Sum.swap_leftInverse.injective _ _
    simpa using this ▸ hi) R hR
  have hsw : ∀ s u : ι → ℝ, eval (Sum.elim u s) (rename Sum.swap p) = eval (Sum.elim s u) p := by
    intro s u
    rw [eval_rename]
    congr 2
    funext a
    rcases a with i | i <;> rfl
  refine ⟨C, hC, fun s u u' hs hu hu' => ?_⟩
  have := h u u' s hu hu' hs
  rwa [hsw, hsw] at this

namespace LocalModel

variable (P : LocalModel ι)

/-- The Lipschitz estimates of the nonlinear terms near zero, in both arguments. -/
theorem exists_lipschitz_both : ∃ L, 0 ≤ L ∧ ∀ (r : ℝ) (s s' u u' : ι → ℝ), r ≤ 1 →
    ‖s‖ ≤ r → ‖s'‖ ≤ r → ‖u‖ ≤ r → ‖u'‖ ≤ r →
    ‖P.dσ s u - P.dσ s' u'‖ ≤ L * r * ‖u - u'‖ + L * ‖u‖ * ‖s - s'‖ ∧
    ‖P.du s u - P.du s' u'‖ ≤ L * r * ‖s - s'‖ + L * ‖s‖ * ‖u - u'‖ := by
  obtain ⟨L₁, hL₁, h1⟩ := exists_common_const (α := ι ⊕ ι) (p := fun a C =>
      ∀ (r : ℝ) (x y : ι ⊕ ι → ℝ), r ≤ 1 → ‖x‖ ≤ r → ‖y‖ ≤ r →
      |eval x (pderiv a P.h) - eval y (pderiv a P.h)| ≤ C * r * ‖x - y‖)
    (fun i a b hab h r x y hr hx hy => (h r x y hr hx hy).trans (by
      have : 0 ≤ r := (norm_nonneg _).trans hx
      gcongr))
    (fun a => exists_lipschitz_small _ fun ν hν => by
      rcases a with i | i
      · exact (P.mon_inl hν).1
      · exact (P.mon_inr hν).1)
  obtain ⟨L₂, hL₂, h2⟩ := exists_common_const (α := ι) (p := fun i C => ∀ s s' u : ι → ℝ,
      ‖s‖ ≤ 1 → ‖s'‖ ≤ 1 → ‖u‖ ≤ 1 → |eval (Sum.elim s u) (pderiv (.inl i) P.h) -
        eval (Sum.elim s' u) (pderiv (.inl i) P.h)| ≤ C * ‖u‖ * ‖s - s'‖)
    (fun i a b hab h s s' u hs hs' hu => (h s s' u hs hs' hu).trans (by gcongr))
    (fun i => exists_lipschitz_mul _ (fun ν hν => (P.mon_inl hν).2) 1 zero_le_one)
  obtain ⟨L₃, hL₃, h3⟩ := exists_common_const (α := ι) (p := fun i C => ∀ s u u' : ι → ℝ,
      ‖s‖ ≤ 1 → ‖u‖ ≤ 1 → ‖u'‖ ≤ 1 → |eval (Sum.elim s u) (pderiv (.inr i) P.h) -
        eval (Sum.elim s u') (pderiv (.inr i) P.h)| ≤ C * ‖s‖ * ‖u - u'‖)
    (fun i a b hab h s s' u hs hs' hu => (h s s' u hs hs' hu).trans (by gcongr))
    (fun i => exists_lipschitz_mul' _ (fun ν hν => (P.mon_inr hν).2) 1 zero_le_one)
  refine ⟨L₁ + L₂ + L₃, by positivity, fun r s s' u u' hr hs hs' hu hu' => ?_⟩
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hs
  have m1 : L₁ ≤ L₁ + L₂ + L₃ := by linarith
  have m2 : L₂ ≤ L₁ + L₂ + L₃ := by linarith
  have m3 : L₃ ≤ L₁ + L₂ + L₃ := by linarith
  constructor
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have e1 := h1 (.inl i) r _ _ hr (norm_sum_elim_le hr0 hs' hu) (norm_sum_elim_le hr0 hs' hu')
    have e2 := h2 i s s' u (hs.trans hr) (hs'.trans hr) (hu.trans hr)
    have e3 := norm_sum_elim_sub_right s' u u'
    have e4 : (P.dσ s u - P.dσ s' u') i =
        (eval (Sum.elim s' u) (pderiv (.inl i) P.h) - eval (Sum.elim s' u') (pderiv (.inl i) P.h)) +
        (eval (Sum.elim s u) (pderiv (.inl i) P.h) - eval (Sum.elim s' u)
            (pderiv (.inl i) P.h)) := by
      simp only [Pi.sub_apply, dσ]; ring
    rw [e4]
    refine (abs_add_le _ _).trans (add_le_add (e1.trans ?_) (e2.trans ?_)) <;> gcongr
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have e1 := h1 (.inr i) r _ _ hr (norm_sum_elim_le hr0 hs hu') (norm_sum_elim_le hr0 hs' hu')
    have e2 := h3 i s u u' (hs.trans hr) (hu.trans hr) (hu'.trans hr)
    have e3 := norm_sum_elim_sub_left s s' u'
    have e4 : (P.du s u - P.du s' u') i =
        (eval (Sum.elim s u') (pderiv (.inr i) P.h) - eval (Sum.elim s' u') (pderiv (.inr i) P.h)) +
        (eval (Sum.elim s u) (pderiv (.inr i) P.h) - eval (Sum.elim s u')
            (pderiv (.inr i) P.h)) := by
      simp only [Pi.sub_apply, du]; ring
    rw [e4]
    refine (abs_add_le _ _).trans (add_le_add (e1.trans ?_) (e2.trans ?_)) <;> gcongr

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_sum_elim :
    Continuous fun p : (ι → ℝ) × (ι → ℝ) => (Sum.elim p.1 p.2 : ι ⊕ ι → ℝ) := by
  refine continuous_pi fun a => ?_
  rcases a with i | i
  · exact (continuous_apply i).comp continuous_fst
  · exact (continuous_apply i).comp continuous_snd

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_eval_sum_elim (q : MvPolynomial (ι ⊕ ι) ℝ) :
    Continuous fun p : (ι → ℝ) × (ι → ℝ) => eval (Sum.elim p.1 p.2) q :=
  Continuous.comp (g := fun x : ι ⊕ ι → ℝ => eval x q)
    (f := fun p : (ι → ℝ) × (ι → ℝ) => (Sum.elim p.1 p.2 : ι ⊕ ι → ℝ))
    (MvPolynomial.continuous_eval q) continuous_sum_elim

theorem continuous_dσ : Continuous fun p : (ι → ℝ) × (ι → ℝ) => P.dσ p.1 p.2 := by
  refine continuous_pi fun i => ?_
  simp only [dσ]
  exact continuous_eval_sum_elim _

theorem continuous_du : Continuous fun p : (ι → ℝ) × (ι → ℝ) => P.du p.1 p.2 := by
  refine continuous_pi fun i => ?_
  simp only [du]
  exact continuous_eval_sum_elim _

end LocalModel

omit [DecidableEq ι] in
theorem PotentialGerm.exists_grad_lipschitz {N : ℕ} (F : PotentialGerm ι N) :
    ∃ K δ : ℝ, 0 ≤ K ∧ 0 < δ ∧ ∀ u u' : ι → ℝ, ‖u‖ ≤ δ → ‖u'‖ ≤ δ →
      ‖F.grad u - F.grad u'‖ ≤ K * ‖u - u'‖ := by
  obtain ⟨K, hK⟩ := F.grad_lipschitz
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 hK
  refine ⟨max K 0, δ / 2, le_max_right _ _, by positivity, fun u u' hu hu' => ?_⟩
  have h1 := h (y := (u, u')) (by
    rw [dist_zero_right, Prod.norm_def]
    exact (max_le hu hu').trans_lt (by linarith))
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

/-- An orbit of the plane part of the map lifts to a link. -/
theorem linked_of_orbit {P : LocalModel ι} {r ρ : ℝ} {N : ℕ} {F G : PotentialGerm ι N} {k : ℕ}
    (y : ℕ → (ι → ℝ) × (ι → ℝ)) (hr : ∀ j ≤ k, ‖y j‖ ≤ r) (h0 : ‖(y 0).2‖ ≤ ρ)
    (hk : ‖(y k).1‖ ≤ ρ) (hF : (y 0).1 = F.grad (y 0).2) (hG : (y k).2 = G.grad (y k).1)
    (hstep : ∀ j < k, P.VStep (y j).1 (y j).2 (y (j + 1)).1 (y (j + 1)).2) :
    ∃ τ, Linked P r F G ρ k τ := by
  let z : ℕ → ℝ := fun n => Nat.rec ((y 0).2 ⬝ᵥ (y 0).1 - F.val (y 0).2)
    (fun j t => t + (y (j + 1)).2 ⬝ᵥ (y (j + 1)).1 - P.gen (y j).1 (y (j + 1)).2) n
  refine ⟨G.val (y k).1 - z k, fun j => (z j, y j), fun j hj => ⟨?_, ?_, rfl⟩, hr, h0, hF, rfl, hk,
    hG, by ring⟩
  · exact fun i => congrFun (hstep j hj).1 i
  · exact fun i => congrFun (hstep j hj).2 i

/-- **Existence of links.** For small labels there are links for all large `k`. -/
theorem exists_linked {ι : Type} [Fintype ι] [DecidableEq ι] (P : LocalModel ι) :
    ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ → ∃ η > 0, ∀ (N : ℕ) (F G : PotentialGerm ι N),
      ‖F.grad 0‖ ≤ η → ‖G.grad 0‖ ≤ η → ∀ ρ > 0, ∀ᶠ k in atTop, ∃ τ, Linked P r F G ρ k τ := by
  obtain ⟨a, C, ha0, ha1, hC, hdec⟩ := P.exists_Lam_decay
  set b := (a + 1) / 2 with hb
  have hab : a < b := by rw [hb]; linarith
  have hb1 : b < 1 := by rw [hb]; linarith
  have hb0 : 0 < b := ha0.trans hab
  set θ := (b + 1) / 2 with hθ
  have hbθ : b < θ := by rw [hθ]; linarith
  have hθ1 : θ < 1 := by rw [hθ]; linarith
  have hθ0 : 0 < θ := hb0.trans hbθ
  obtain ⟨K₁, N₁, hK₁, le₁, up₁, add₁, con₁⟩ :=
    exists_adapted_norm ha0 hC (fun k x => (hdec k x).1) hab
  obtain ⟨K₂, N₂, hK₂, le₂, up₂, add₂, con₂⟩ :=
    exists_adapted_norm ha0 hC (fun k x => (hdec k x).2) hab
  set KN := K₁ + K₂ + 1 with hKN
  have hKN1 : 1 ≤ KN := by linarith
  have hKN0 : 0 ≤ KN := by linarith
  have up₁' : ∀ x, N₁ x ≤ KN * ‖x‖ := fun x =>
    (up₁ x).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have up₂' : ∀ x, N₂ x ≤ KN * ‖x‖ := fun x =>
    (up₂ x).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  obtain ⟨L₀, hL₀, hsmall⟩ := P.exists_small
  obtain ⟨L₁, hL₁, hlip⟩ := P.exists_lipschitz_both
  set S := KN * (L₀ + L₁) + 1 with hS
  have hS0 : 0 < S := by positivity
  refine ⟨min 1 ((θ - b) / S), lt_min one_pos (div_pos (by linarith) hS0), fun r hr hr₀ => ?_⟩
  have hr1 : r ≤ 1 := hr₀.trans (min_le_left _ _)
  have hrS : r * S ≤ θ - b := (le_div_iff₀ hS0).1 (hr₀.trans (min_le_right _ _))
  have hrL₀ : KN * (L₀ * r) ≤ θ - b := by
    have h1 : 0 ≤ KN * L₁ * r := by positivity
    have h2 : r * S = KN * (L₀ * r) + KN * L₁ * r + r := by rw [hS]; ring
    linarith
  have hrL₁ : KN * (L₁ * r) ≤ θ - b := by
    have h1 : 0 ≤ KN * L₀ * r := by positivity
    have h2 : r * S = KN * (L₁ * r) + KN * L₀ * r + r := by rw [hS]; ring
    linarith
  refine ⟨r / (2 * KN), by positivity, fun N F G hF0 hG0 ρ hρ => ?_⟩
  obtain ⟨KF, δF, hKF, hδF, hF⟩ := F.exists_grad_lipschitz
  obtain ⟨KG, δG, hKG, hδG, hG⟩ := G.exists_grad_lipschitz
  set K₀ := KF + KG with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  set κ := Real.sqrt θ with hκ
  have hκ0 : 0 < κ := Real.sqrt_pos.2 hθ0
  have hκκ : κ * κ = θ := Real.mul_self_sqrt hθ0.le
  have hκ1 : κ < 1 := by
    rw [hκ, Real.sqrt_lt' one_pos]; simpa using hθ1
  set lam := (1 + κ) / 2 with hlam
  have hlκ : 0 < lam - κ := by rw [hlam]; linarith
  have hlam0 : 0 < lam := by linarith
  have hlam1 : lam < 1 := by rw [hlam]; linarith
  set L := KN * L₁ with hL
  have hL0 : 0 ≤ L := by positivity
  set K' := 1 + L * r / ((lam - κ) * θ) + KN * K₀ / lam with hK'
  have hq1 : 0 ≤ L * r / ((lam - κ) * θ) := by positivity
  have hq2 : 0 ≤ KN * K₀ / lam := by positivity
  have hK'0 : 0 < K' := by linarith
  -- the conditions for large `k`
  have hlim : ∀ c : ℝ, Tendsto (fun k : ℕ => c * θ ^ k) atTop (𝓝 0) := fun c => by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1).const_mul c
    rwa [mul_zero] at this
  filter_upwards [(hlim r).eventually_le_const hδF, (hlim r).eventually_le_const hδG,
    (hlim r).eventually_le_const hρ,
    (hlim (K₀ * r)).eventually_le_const (by positivity : 0 < r / (2 * KN)),
    (hlim (K' * L * r)).eventually_le_const (mul_pos hlκ hθ0),
    (hlim (KN * K₀ * K')).eventually_le_const hlam0] with k h1 h2 h3 h4 h5 h6
  have hbd : ∀ (φ : (ι → ℝ) → ι → ℝ) (Nm : (ι → ℝ) → ℝ), (∀ x, Nm x ≤ KN * ‖x‖) →
      ‖φ 0‖ ≤ r / (2 * KN) →
      (∀ u u', ‖u‖ ≤ r * θ ^ k → ‖u'‖ ≤ r * θ ^ k → ‖φ u - φ u'‖ ≤ K₀ * ‖u - u'‖) →
      ∀ u, ‖u‖ ≤ r * θ ^ k → Nm (φ u) ≤ r := by
    intro φ Nm hNm h0 hφ u hu
    have e1 := hφ u 0 hu (by rw [norm_zero]; positivity)
    rw [sub_zero] at e1
    have e2 : K₀ * ‖u‖ ≤ r / (2 * KN) :=
      (mul_le_mul_of_nonneg_left hu hK₀0).trans (by rw [← mul_assoc]; exact h4)
    have e3 : ‖φ u‖ ≤ r / KN := by
      have e4 : φ u = φ 0 + (φ u - φ 0) := by abel
      have e5 : r / KN = r / (2 * KN) + r / (2 * KN) := by field_simp; ring
      rw [e4, e5]
      exact (norm_add_le _ _).trans (add_le_add h0 (e1.trans e2))
    calc Nm (φ u) ≤ KN * ‖φ u‖ := hNm _
      _ ≤ KN * (r / KN) := mul_le_mul_of_nonneg_left e3 hKN0
      _ = r := by field_simp
  have hFs : ∀ u u' : ι → ℝ, ‖u‖ ≤ r * θ ^ k → ‖u'‖ ≤ r * θ ^ k →
      ‖F.grad u - F.grad u'‖ ≤ K₀ * ‖u - u'‖ := fun u u' hu hu' =>
    (hF u u' (hu.trans h1) (hu'.trans h1)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hGs : ∀ u u' : ι → ℝ, ‖u‖ ≤ r * θ ^ k → ‖u'‖ ≤ r * θ ^ k →
      ‖G.grad u - G.grad u'‖ ≤ K₀ * ‖u - u'‖ := fun u u' hu hu' =>
    (hG u u' (hu.trans h2) (hu'.trans h2)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have n1 : ∀ x, 0 ≤ N₁ x := fun x => (norm_nonneg x).trans (le₁ x)
  have n2 : ∀ x, 0 ≤ N₂ x := fun x => (norm_nonneg x).trans (le₂ x)
  have data : BVData (fun s u => P.Lam.mulVec u + P.dσ s u)
      (fun s u => P.Lam.transpose.mulVec s + P.du s u) F.grad G.grad N₁ N₂ k θ κ lam K' r L KN
      K₀ := by
    refine ⟨hθ0, hκ0, hκ1, hκκ, hlam0.le, hlam1, hK'0, hr.le, hL0, hKN0, hK₀0, le₁, le₂, up₁', up₂',
      ?_, ?_, ?_, ?_, ?_, ?_, hbd _ _ up₂' hF0 hFs, hbd _ _ up₁' hG0 hGs, hFs, hGs, h5, h6, ?_, ?_⟩
    · exact ((Continuous.matrix_mulVec continuous_const continuous_snd)).add P.continuous_dσ
    · exact ((Continuous.matrix_mulVec continuous_const continuous_fst)).add P.continuous_du
    · intro s u hs hu
      have e1 := (hsmall r s u hr1 ((le₂ s).trans hs) ((le₁ u).trans hu)).1
      calc N₁ (P.Lam.mulVec u + P.dσ s u) ≤ N₁ (P.Lam.mulVec u) + N₁ (P.dσ s u) := add₁ _ _
        _ ≤ b * N₁ u + KN * (L₀ * r * N₁ u) := by
            refine add_le_add (con₁ u) ((up₁' _).trans (mul_le_mul_of_nonneg_left ?_ hKN0))
            exact e1.trans (mul_le_mul_of_nonneg_left (le₁ u) (by positivity))
        _ = b * N₁ u + KN * (L₀ * r) * N₁ u := by ring
        _ ≤ b * N₁ u + (θ - b) * N₁ u := by
            have := mul_le_mul_of_nonneg_right hrL₀ (n1 u); linarith
        _ = _ := by ring
    · intro s u hs hu
      have e1 := (hsmall r s u hr1 ((le₂ s).trans hs) ((le₁ u).trans hu)).2
      calc N₂ (P.Lam.transpose.mulVec s + P.du s u) ≤
            N₂ (P.Lam.transpose.mulVec s) + N₂ (P.du s u) := add₂ _ _
        _ ≤ b * N₂ s + KN * (L₀ * r * N₂ s) := by
            refine add_le_add (con₂ s) ((up₂' _).trans (mul_le_mul_of_nonneg_left ?_ hKN0))
            exact e1.trans (mul_le_mul_of_nonneg_left (le₂ s) (by positivity))
        _ = b * N₂ s + KN * (L₀ * r) * N₂ s := by ring
        _ ≤ b * N₂ s + (θ - b) * N₂ s := by
            have := mul_le_mul_of_nonneg_right hrL₀ (n2 s); linarith
        _ = _ := by ring
    · intro s u s' u' hs hu hs' hu'
      have e1 := (hlip r s s' u u' hr1 ((le₂ s).trans hs) ((le₂ s').trans hs')
        ((le₁ u).trans hu) ((le₁ u').trans hu')).1
      have e2 : (P.Lam.mulVec u + P.dσ s u) - (P.Lam.mulVec u' + P.dσ s' u') =
          P.Lam.mulVec (u - u') + (P.dσ s u - P.dσ s' u') := by
        rw [Matrix.mulVec_sub]; abel
      have e3 : ‖P.dσ s u - P.dσ s' u'‖ ≤ L₁ * r * N₁ (u - u') + L₁ * N₁ u * N₂ (s - s') := by
        refine e1.trans (add_le_add (mul_le_mul_of_nonneg_left (le₁ _) (by positivity)) ?_)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (le₁ u) hL₁) (le₂ _) (norm_nonneg _)
          (mul_nonneg hL₁ (n1 u))
      change N₁ ((P.Lam.mulVec u + P.dσ s u) - (P.Lam.mulVec u' + P.dσ s' u')) ≤ _
      rw [e2]
      have e4 := mul_le_mul_of_nonneg_right hrL₁ (n1 (u - u'))
      calc _ ≤ b * N₁ (u - u') +
            KN * (L₁ * r * N₁ (u - u') + L₁ * N₁ u * N₂ (s - s')) :=
            (add₁ _ _).trans (add_le_add (con₁ _)
              ((up₁' _).trans (mul_le_mul_of_nonneg_left e3 hKN0)))
        _ = b * N₁ (u - u') + KN * (L₁ * r) * N₁ (u - u') + L * N₁ u * N₂ (s - s') := by
            rw [hL]; ring
        _ ≤ _ := by linarith
    · intro s u s' u' hs hu hs' hu'
      have e1 := (hlip r s s' u u' hr1 ((le₂ s).trans hs) ((le₂ s').trans hs')
        ((le₁ u).trans hu) ((le₁ u').trans hu')).2
      have e2 : (P.Lam.transpose.mulVec s + P.du s u) - (P.Lam.transpose.mulVec s' + P.du s' u') =
          P.Lam.transpose.mulVec (s - s') + (P.du s u - P.du s' u') := by
        rw [Matrix.mulVec_sub]; abel
      have e3 : ‖P.du s u - P.du s' u'‖ ≤ L₁ * r * N₂ (s - s') + L₁ * N₂ s * N₁ (u - u') := by
        refine e1.trans (add_le_add (mul_le_mul_of_nonneg_left (le₂ _) (by positivity)) ?_)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (le₂ s) hL₁) (le₁ _) (norm_nonneg _)
          (mul_nonneg hL₁ (n2 s))
      change N₂ ((P.Lam.transpose.mulVec s + P.du s u) -
        (P.Lam.transpose.mulVec s' + P.du s' u')) ≤ _
      rw [e2]
      have e4 := mul_le_mul_of_nonneg_right hrL₁ (n2 (s - s'))
      calc _ ≤ b * N₂ (s - s') +
            KN * (L₁ * r * N₂ (s - s') + L₁ * N₂ s * N₁ (u - u')) :=
            (add₂ _ _).trans (add_le_add (con₂ _)
              ((up₂' _).trans (mul_le_mul_of_nonneg_left e3 hKN0)))
        _ = b * N₂ (s - s') + KN * (L₁ * r) * N₂ (s - s') + L * N₂ s * N₁ (u - u') := by
            rw [hL]; ring
        _ ≤ _ := by linarith
    · have e1 : L * r / ((lam - κ) * θ) ≤ K' := by linarith
      rw [div_le_iff₀ (mul_pos hlκ hθ0)] at e1
      linarith
    · have e1 : KN * K₀ / lam ≤ K' := by linarith
      rw [div_le_iff₀ hlam0] at e1
      linarith
  obtain ⟨y, hy, hy0, hyk, hyB, hyA⟩ := data.exists_solution
  have hpow : ∀ j : ℕ, r * θ ^ j ≤ r := fun j =>
    mul_le_of_le_one_right hr.le (pow_le_one₀ hθ0.le hθ1.le)
  refine linked_of_orbit y (fun j hj => ?_) ?_ ?_ hy0 hyk fun j hj => ⟨hyA j hj, hyB j hj⟩
  · rw [Prod.norm_def]
    exact max_le ((hy j hj).1.trans (hpow _)) ((hy j hj).2.trans (hpow _))
  · exact ((hy 0 (Nat.zero_le k)).2.trans (by simp)).trans h3
  · exact (hy k le_rfl).1.trans h3

end ContactRigidity
