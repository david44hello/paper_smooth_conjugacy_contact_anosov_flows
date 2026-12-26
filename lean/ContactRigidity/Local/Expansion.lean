-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Local.Orbit
public import ContactRigidity.Local.TimeEval

/-!
# The expansion of the linking times

The time that links the `k`-th iterate of an unstable plaque with a stable plaque has an expansion
`∑ x_b (k) exp (-b k)` through the weight `B`, where the `x_b` are exponential polynomials with unit
frequencies. The values `x_b (0)` are the coefficients of the formal stationary value.
-/

@[expose] public section

open MvPolynomial Filter Topology
open scoped NNReal

namespace ContactRigidity

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### The stable potential in the coordinates without linear part -/

/-- The potential `G ((Uᵀ) ^ k x)` over the ring of sequences. -/
noncomputable def LocalModel.Gs (P : LocalModel ι) (G : MvPolynomial ι ℝ) : MvPolynomial ι RSeq :=
  aeval (fun i => ∑ l, C (powS P.unitSpec_U.transpose i l) * X l) G

theorem LocalModel.map_Gs (P : LocalModel ι) (G : MvPolynomial ι ℝ) (k : ℕ) :
    map (evS k) (P.Gs G) = aeval (fun i => ∑ l, C ((P.U.transpose ^ k) i l) * X l) G := by
  refine MvPolynomial.funext fun x => ?_
  rw [eval_aeval_linear, LocalModel.Gs, eval_map_aeval]
  congr 2
  funext i
  simp only [map_sum, map_mul, map_C, map_X, eval_C, eval_X, evS_powS]
  rfl

theorem LocalModel.map_Gs_zero (P : LocalModel ι) (G : MvPolynomial ι ℝ) :
    map (evS 0) (P.Gs G) = G := by
  refine MvPolynomial.funext fun x => ?_
  rw [P.map_Gs, eval_aeval_linear, pow_zero, Matrix.one_mulVec]

theorem LocalModel.gv_Gs (P : LocalModel ι) (G : MvPolynomial ι ℝ) (k : ℕ) (x : ι → ℝ) :
    gv (P.Gs G) k x = eval ((P.U.transpose ^ k).mulVec x) G := by
  rw [gv, P.map_Gs, eval_aeval_linear]

theorem LocalModel.gd_Gs (P : LocalModel ι) (G : MvPolynomial ι ℝ) (k : ℕ) (x : ι → ℝ) :
    gd (P.Gs G) k x =
      (P.U ^ k).mulVec fun i => eval ((P.U.transpose ^ k).mulVec x) (pderiv i G) := by
  funext i
  rw [gd, ← pderiv_map, P.map_Gs, pderiv_aeval_linear (fun a b => (P.U.transpose ^ k) a b), map_sum]
  change _ = ∑ l, (P.U ^ k) i l * eval ((P.U.transpose ^ k).mulVec x) (pderiv l G)
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, eval_C, eval_aeval_linear, ← Matrix.transpose_pow, Matrix.transpose_apply]

/-! ### Comparison of approximate critical pairs -/

omit [DecidableEq ι] in
/-- Two approximate critical pairs have nearly the same value. -/
theorem value_compare {D : Matrix ι ι ℝ} {e K ε : ℝ} (he : 0 ≤ e) (hK : 1 ≤ K)
    (hD : ∀ x : ι → ℝ, ‖D.mulVec x‖ ≤ e * ‖x‖) (hKe : K * e ≤ 1 / 2)
    {g₁ g₂ : (ι → ℝ) → ℝ} {d₁ d₂ : (ι → ℝ) → ι → ℝ}
    (hg₁ : ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → |g₁ x - g₁ y| ≤ K * ‖x - y‖ ∧ ‖d₁ x - d₁ y‖ ≤ K * ‖x - y‖)
    (hg₂ : ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → |g₂ x - g₂ y| ≤ K * ‖x - y‖ ∧ ‖d₂ x - d₂ y‖ ≤ K * ‖x - y‖)
    {a w a' w' : ι → ℝ} (ha : ‖a‖ ≤ K) (hw : ‖w‖ ≤ K) (ha' : ‖a'‖ ≤ K) (hw' : ‖w'‖ ≤ K)
    (h1 : ‖a - d₁ (D.mulVec w)‖ ≤ ε) (h2 : ‖w - d₂ (D.mulVec a)‖ ≤ ε)
    (h1' : ‖a' - d₁ (D.mulVec w')‖ ≤ ε) (h2' : ‖w' - d₂ (D.mulVec a')‖ ≤ ε) :
    |(g₁ (D.mulVec w) + g₂ (D.mulVec a) - D.mulVec a ⬝ᵥ w) -
      (g₁ (D.mulVec w') + g₂ (D.mulVec a') - D.mulVec a' ⬝ᵥ w')| ≤
      4 * (1 + Fintype.card ι) * ε := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hball : ∀ x : ι → ℝ, ‖x‖ ≤ K → ‖D.mulVec x‖ ≤ 1 / 2 := fun x hx => by
    calc _ ≤ e * ‖x‖ := hD x
      _ ≤ e * K := mul_le_mul_of_nonneg_left hx he
      _ ≤ _ := by linarith
  have hball' : ∀ x : ι → ℝ, ‖x‖ ≤ K → ‖D.mulVec x‖ ≤ 1 := fun x hx =>
    (hball x hx).trans (by norm_num)
  have hdiff : ∀ x y : ι → ℝ, K * ‖D.mulVec x - D.mulVec y‖ ≤ 1 / 2 * ‖x - y‖ := fun x y => by
    rw [← Matrix.mulVec_sub]
    calc _ ≤ K * (e * ‖x - y‖) := mul_le_mul_of_nonneg_left (hD _) hK0
      _ = (K * e) * ‖x - y‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hKe (norm_nonneg _)
  have tri : ∀ x y p q : ι → ℝ, ‖x - y‖ ≤ ‖x - p‖ + ‖y - q‖ + ‖p - q‖ := fun x y p q => by
    have h : x - y = (x - p) - (y - q) + (p - q) := by abel
    rw [h]
    exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  set S₁ := ‖a - a'‖ with hS₁
  set S₂ := ‖w - w'‖ with hS₂
  have s1 : S₁ ≤ 2 * ε + 1 / 2 * S₂ := by
    have := (hg₁ _ _ (hball' w hw) (hball' w' hw')).2.trans (hdiff w w')
    linarith [tri a a' (d₁ (D.mulVec w)) (d₁ (D.mulVec w'))]
  have s2 : S₂ ≤ 2 * ε + 1 / 2 * S₁ := by
    have := (hg₂ _ _ (hball' a ha) (hball' a' ha')).2.trans (hdiff a a')
    linarith [tri w w' (d₂ (D.mulVec a)) (d₂ (D.mulVec a'))]
  have hS : S₁ + S₂ ≤ 8 * ε := by linarith
  have v1 := (hg₁ _ _ (hball' w hw) (hball' w' hw')).1.trans (hdiff w w')
  have v2 := (hg₂ _ _ (hball' a ha) (hball' a' ha')).1.trans (hdiff a a')
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hKe0 : 0 ≤ e * K := mul_nonneg he hK0
  have v3 : |D.mulVec a ⬝ᵥ w - D.mulVec a' ⬝ᵥ w'| ≤ n / 2 * (S₁ + S₂) := by
    have h : D.mulVec a ⬝ᵥ w - D.mulVec a' ⬝ᵥ w' =
        D.mulVec (a - a') ⬝ᵥ w + D.mulVec a' ⬝ᵥ (w - w') := by
      rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]; ring
    rw [h]
    refine (abs_add_le _ _).trans ?_
    have w1 : |D.mulVec (a - a') ⬝ᵥ w| ≤ n / 2 * S₁ := by
      refine (abs_dotProduct_le _ _).trans ?_
      calc n * ‖D.mulVec (a - a')‖ * ‖w‖ ≤ n * (e * S₁) * K := by gcongr; exact hD _
        _ = (K * e) * (n * S₁) := by ring
        _ ≤ 1 / 2 * (n * S₁) := mul_le_mul_of_nonneg_right hKe (by positivity)
        _ = _ := by ring
    have w2 : |D.mulVec a' ⬝ᵥ (w - w')| ≤ n / 2 * S₂ := by
      refine (abs_dotProduct_le _ _).trans ?_
      calc n * ‖D.mulVec a'‖ * S₂ ≤ n * (1 / 2) * S₂ := by gcongr; exact hball a' ha'
        _ = _ := by ring
    linarith
  have hfin : n / 2 * (S₁ + S₂) ≤ n / 2 * (8 * ε) := mul_le_mul_of_nonneg_left hS (by positivity)
  rw [abs_le] at v1 v2 v3 ⊢
  constructor <;> linarith [v1.1, v1.2, v2.1, v2.2, v3.1, v3.2]

/-! ### Germs of potentials -/

/-- The gradient of the Taylor polynomial. -/
noncomputable def gradJ (F : MvPolynomial ι ℝ) (y : ι → ℝ) : ι → ℝ := fun i => eval y (pderiv i F)

omit [DecidableEq ι] in
theorem PotentialGerm.exists_bound {N : ℕ} (F : PotentialGerm ι N) :
    ∃ A ρ : ℝ, 0 ≤ A ∧ 0 < ρ ∧ ∀ y : ι → ℝ, ‖y‖ ≤ ρ →
      ‖F.grad y - gradJ F.jet y‖ ≤ A * ‖y‖ ^ N ∧ |F.val y - eval y F.jet| ≤ A * ‖y‖ ^ (N + 1) := by
  classical
  obtain ⟨A₀, hA₀, h0⟩ := F.val_jet.exists_nonneg
  have h1 := fun i => (F.grad_jet i).exists_nonneg
  choose A hA h1 using h1
  have h2 : ∀ᶠ y in 𝓝 (0 : ι → ℝ), (∀ i, ‖F.grad y i - eval y (pderiv i F.jet)‖ ≤
      A i * ‖‖y‖ ^ N‖) ∧ ‖F.val y - eval y F.jet‖ ≤ A₀ * ‖‖y‖ ^ (N + 1)‖ :=
    (eventually_all.2 fun i => (h1 i).bound).and h0.bound
  obtain ⟨ρ, hρ, h3⟩ := Metric.eventually_nhds_iff.1 h2
  refine ⟨A₀ + ∑ i, A i, ρ / 2, add_nonneg hA₀ (Finset.sum_nonneg fun i _ => hA i), by positivity,
    fun y hy => ?_⟩
  obtain ⟨h4, h5⟩ := h3 (y := y) (by rw [dist_zero_right]; linarith)
  have hs : ∀ i, A i ≤ ∑ i, A i := fun i =>
    Finset.single_le_sum (fun i _ => hA i) (Finset.mem_univ i)
  have hs0 : 0 ≤ ∑ i, A i := Finset.sum_nonneg fun i _ => hA i
  constructor
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have := h4 i
    rw [norm_pow, norm_norm] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    linarith [hs i]
  · rw [norm_pow, norm_norm] at h5
    refine h5.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    linarith

omit [DecidableEq ι] in
/-- The Lipschitz constant of a polynomial and of its gradient on the ball of radius `2`. -/
theorem exists_lipschitz_grad (F : MvPolynomial ι ℝ) : ∃ L, 0 ≤ L ∧ ∀ x y : ι → ℝ,
    ‖x‖ ≤ 2 → ‖y‖ ≤ 2 → |eval x F - eval y F| ≤ L * ‖x - y‖ ∧
    ‖gradJ F x - gradJ F y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨L₁, hL₁, h1⟩ := exists_lipschitz_poly F 2 (by norm_num)
  obtain ⟨L₂, hL₂, h2⟩ := exists_common_const (α := ι) (p := fun i C => ∀ x y : ι → ℝ,
      ‖x‖ ≤ 2 → ‖y‖ ≤ 2 → |eval x (pderiv i F) - eval y (pderiv i F)| ≤ C * ‖x - y‖)
    (fun i a b hab h x y hx hy => (h x y hx hy).trans (by gcongr))
    (fun i => by
      obtain ⟨C, hC, h⟩ := exists_lipschitz_poly (pderiv i F) 2 (by norm_num)
      exact ⟨C, hC, fun x y hx hy => (h x y hx hy).2⟩)
  refine ⟨L₁ + L₂, by positivity, fun x y hx hy => ⟨?_, ?_⟩⟩
  · refine (h1 x y hx hy).2.trans ?_
    gcongr; linarith
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    refine (h2 i x y hx hy).trans ?_
    gcongr; linarith

/-! ### The value at the end of an orbit -/

/-- The end point of a linking orbit is an approximate critical pair, and the time is nearly its
value. -/
theorem link_value (P : LocalModel ι) {N : ℕ} (G : PotentialGerm ι N) (g : MvPolynomial ι RSeq)
    {k : ℕ} {s u : ι → ℝ} {z τ K Ω T L : ℝ} (hL : 0 ≤ L)
    (hU : ∀ x : ι → ℝ, ‖(P.U ^ k).mulVec x‖ ≤ K * ‖x‖) (hK : 0 ≤ K)
    (hLip : ∀ x y : ι → ℝ, ‖x‖ ≤ 2 → ‖y‖ ≤ 2 → |eval x G.jet - eval y G.jet| ≤ L * ‖x - y‖ ∧
      ‖gradJ G.jet x - gradJ G.jet y‖ ≤ L * ‖x - y‖)
    (hs1 : ‖s‖ ≤ 1) (hu1 : ‖u‖ ≤ 1) (hΩ1 : Ω ≤ 1)
    (h1 : ‖s - (P.Lam.transpose ^ k).mulVec (gd g k ((P.Lam ^ k).mulVec u))‖ ≤ Ω)
    (h2 : |z - u ⬝ᵥ s + gv g k ((P.Lam ^ k).mulVec u)| ≤ Ω)
    (hu : u = G.grad s) (hτ : z + τ = G.val s)
    (hG1 : ‖G.grad s - gradJ G.jet s‖ ≤ T) (hG2 : |G.val s - eval s G.jet| ≤ T) :
    let D := scal P.w (-k)
    let a := gd g k (D.mulVec ((P.U ^ k).mulVec u))
    let w := (P.U ^ k).mulVec u
    (P.Lam ^ k).mulVec u = D.mulVec w ∧
    ‖w - gd (P.Gs G.jet) k (D.mulVec a)‖ ≤ K * (T + L * Ω) ∧
    |τ - (gv g k (D.mulVec w) + gv (P.Gs G.jet) k (D.mulVec a) - D.mulVec a ⬝ᵥ w)| ≤
      T + L * Ω + Ω + Fintype.card ι * Ω := by
  intro D a w
  have e1 : (P.Lam ^ k).mulVec u = D.mulVec w := by
    rw [P.Lam_pow', ← Matrix.mulVec_mulVec]
  set p := (P.Lam.transpose ^ k).mulVec a with hp
  have e2 : (P.U.transpose ^ k).mulVec (D.mulVec a) = p := by
    rw [hp, P.Lam_transpose_pow, Matrix.mulVec_mulVec,
      ((P.respW_U.transpose.pow k).commute_scal _).eq]
  rw [e1] at h1 h2
  change ‖s - p‖ ≤ Ω at h1
  have hp2 : ‖p‖ ≤ 2 := by
    have h3 : p = s - (s - p) := by abel
    rw [h3]
    linarith [norm_sub_le s (s - p)]
  obtain ⟨l1, l2⟩ := hLip s p (by linarith) hp2
  have l1' := l1.trans (mul_le_mul_of_nonneg_left h1 hL)
  have l2' := l2.trans (mul_le_mul_of_nonneg_left h1 hL)
  refine ⟨e1, ?_, ?_⟩
  · rw [P.gd_Gs, e2]
    change ‖(P.U ^ k).mulVec u - (P.U ^ k).mulVec (gradJ G.jet p)‖ ≤ _
    rw [← Matrix.mulVec_sub]
    refine (hU _).trans (mul_le_mul_of_nonneg_left ?_ hK)
    have h3 : u - gradJ G.jet p = (G.grad s - gradJ G.jet s) +
        (gradJ G.jet s - gradJ G.jet p) := by rw [hu]; abel
    rw [h3]
    exact (norm_add_le _ _).trans (add_le_add hG1 l2')
  · rw [P.gv_Gs, e2]
    have e3 : D.mulVec a ⬝ᵥ w = p ⬝ᵥ u := by
      rw [← e2, ← Matrix.transpose_pow, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
    have h3 : |(s - p) ⬝ᵥ u| ≤ Fintype.card ι * Ω := by
      refine (abs_dotProduct_le _ _).trans ?_
      calc (Fintype.card ι : ℝ) * ‖s - p‖ * ‖u‖ ≤ Fintype.card ι * Ω * 1 := by
            have := (norm_nonneg _).trans h1
            gcongr
        _ = _ := mul_one _
    have h4 : τ - (gv g k (D.mulVec w) + eval p G.jet - D.mulVec a ⬝ᵥ w) =
        (G.val s - eval s G.jet) + (eval s G.jet - eval p G.jet)
        - (z - u ⬝ᵥ s + gv g k (D.mulVec w)) - (s - p) ⬝ᵥ u := by
      rw [e3, sub_dotProduct, dotProduct_comm u s]
      linarith
    rw [h4]
    rw [abs_le] at hG2 l1' h2 h3 ⊢
    constructor <;> linarith [hG2.1, hG2.2, l1'.1, l1'.2, h2.1, h2.2, h3.1, h3.2]

/-- The value of a dilated argument at `t = exp (-k)`. -/
theorem evT_dil (w : ι → ℝ≥0) (x : ι → TimeRing RSeq) (k : ℕ) :
    (fun i => evT k (dil w x i)) = (scal w (-k)).mulVec fun i => evT k (x i) := by
  funext i
  rw [scal_mulVec, dil, map_mul, evT_tpow]
  congr 2; ring

theorem evT_critValue (w : ι → ℝ≥0) (g G : MvPolynomial ι RSeq) (a u : ι → TimeRing RSeq) (k : ℕ) :
    evT k (critValue w g G a u) =
      gv g k ((scal w (-k)).mulVec fun i => evT k (u i)) +
      gv G k ((scal w (-k)).mulVec fun i => evT k (a i)) -
      ((scal w (-k)).mulVec fun i => evT k (a i)) ⬝ᵥ fun i => evT k (u i) := by
  rw [critValue, map_sub, map_add, evT_aeval, evT_aeval, evT_dil, evT_dil, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, evT_tpow, scal_mulVec]
  congr 3; ring

/-- A link in a smaller ball is a link in a larger ball. -/
theorem Linked.mono {P : LocalModel ι} {r r' ρ ρ' : ℝ} {N : ℕ} {F G : PotentialGerm ι N} {k : ℕ}
    {τ : ℝ} (h : Linked P r F G ρ k τ) (hr : r ≤ r') (hρ : ρ ≤ ρ') : Linked P r' F G ρ' k τ := by
  obtain ⟨c, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨c, h1, fun j hj => (h2 j hj).trans hr, h3.trans hρ, h4, h5, h6.trans hρ, h7, h8⟩

end ContactRigidity
