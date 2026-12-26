-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Local.Taylor

/-!
# Orders of vanishing of germs and of polynomials

Germs at `0` are compared up to `O (‖w‖ ^ n)`. A polynomial that vanishes to order `n` has no
monomial of degree below `n`, and all derivatives of order at most `k` of a smooth germ that
vanishes to order `k + 1` are zero.
-/

@[expose] public section

open MvPolynomial Filter Topology Asymptotics
open scoped ContDiff

namespace ContactRigidity

section Basic

variable {E : Type*} [NormedAddCommGroup E]

theorem isBigO_norm_pow {m n : ℕ} (h : m ≤ n) :
    (fun w : E => ‖w‖ ^ n) =O[𝓝 0] fun w => ‖w‖ ^ m := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : E) one_pos] with w hw
  rw [one_mul, norm_pow, norm_pow, norm_norm]
  exact pow_le_pow_of_le_one (norm_nonneg _) (mem_ball_zero_iff.1 hw).le h

theorem coeff_add_apply {σ : Type*} (p q : MvPolynomial σ ℝ) (s : σ →₀ ℕ) :
    (p + q).coeff s = p.coeff s + q.coeff s := by simp

theorem coeff_sub_apply {σ : Type*} (p q : MvPolynomial σ ℝ) (s : σ →₀ ℕ) :
    (p - q).coeff s = p.coeff s - q.coeff s := by simp

/-- Every monomial has degree at least `m`. -/
def MinDeg {σ : Type*} (m : ℕ) (p : MvPolynomial σ ℝ) : Prop := ∀ s, p.coeff s ≠ 0 → m ≤ s.degree

theorem MinDeg.mono {σ : Type*} {m n : ℕ} (h : n ≤ m) {p : MvPolynomial σ ℝ} (hp : MinDeg m p) :
    MinDeg n p := fun s hs => h.trans (hp s hs)

theorem MinDeg.add {σ : Type*} {m : ℕ} {p q : MvPolynomial σ ℝ} (hp : MinDeg m p)
    (hq : MinDeg m q) : MinDeg m (p + q) := by
  intro s hs
  by_cases h : p.coeff s = 0
  · refine hq s fun h1 => hs ?_
    rw [coeff_add_apply, h, h1, add_zero]
  · exact hp s h

theorem MinDeg.pderiv {σ : Type*} {m : ℕ} {p : MvPolynomial σ ℝ} (hp : MinDeg (m + 1) p) (i : σ) :
    MinDeg m (pderiv i p) := by
  intro s hs
  rw [coeff_pderiv] at hs
  have h1 := hp _ (left_ne_zero_of_mul hs)
  rw [map_add, Finsupp.degree_single] at h1
  omega

theorem minDeg_of_isHomogeneous {σ : Type*} {m : ℕ} {p : MvPolynomial σ ℝ}
    (hp : p.IsHomogeneous m) : MinDeg m p := by
  intro s hs
  by_contra h
  exact hs (hp.coeff_eq_zero (by omega))

variable {σ : Type*} {x y : E → σ → ℝ}

theorem isBigO_monomial (hx : ∀ j, (fun w => x w j) =O[𝓝 0] fun w => ‖w‖ ^ 1) (s : σ →₀ ℕ) :
    (fun w => s.prod fun j n => x w j ^ n) =O[𝓝 0] fun w => ‖w‖ ^ s.degree := by
  classical
  induction s using Finsupp.induction_linear with
  | zero => simpa using isBigO_refl (fun _ : E => (1 : ℝ)) (𝓝 0)
  | add s t hs ht =>
    simp only [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _), map_add, pow_add]
    exact hs.mul ht
  | single j n =>
    have h1 : ∀ w, ((Finsupp.single j n).prod fun j n => x w j ^ n) = x w j ^ n := fun w =>
      Finsupp.prod_single_index (pow_zero _)
    simp only [h1, Finsupp.degree_single]
    simpa using (hx j).pow n

theorem isBigO_monomial_sub {l : ℕ} (hx : ∀ j, (fun w => x w j) =O[𝓝 0] fun w => ‖w‖ ^ 1)
    (hy : ∀ j, (fun w => y w j) =O[𝓝 0] fun w => ‖w‖ ^ 1)
    (hxy : ∀ j, (fun w => x w j - y w j) =O[𝓝 0] fun w => ‖w‖ ^ (l + 1)) (s : σ →₀ ℕ) :
    (fun w => (s.prod fun j n => x w j ^ n) - s.prod fun j n => y w j ^ n) =O[𝓝 0]
      fun w => ‖w‖ ^ (s.degree + l) := by
  classical
  induction s using Finsupp.induction_linear with
  | zero => simpa using isBigO_zero _ _
  | add s t hs ht =>
    simp only [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _), map_add]
    have h1 := (isBigO_monomial hx s).mul ht
    have h2 := hs.mul (isBigO_monomial hy t)
    refine ((h1.congr_right fun w => ?_).add (h2.congr_right fun w => ?_)).congr_left fun w => ?_
    all_goals ring
  | single j n =>
    have h1 : ∀ (z : σ → ℝ) (n : ℕ), ((Finsupp.single j n).prod fun j n => z j ^ n) = z j ^ n :=
      fun z n => Finsupp.prod_single_index (pow_zero _)
    simp only [h1, Finsupp.degree_single]
    induction n with
    | zero => simpa using isBigO_zero _ _
    | succ n ih =>
      have h2 := ((hx j).pow n).mul (hxy j)
      have h3 := ih.mul (hy j)
      refine ((h2.congr_right fun w => ?_).add (h3.congr_right fun w => ?_)).congr_left fun w => ?_
      all_goals ring

theorem eval_eq_sum_prod (p : MvPolynomial σ ℝ) (z : σ → ℝ) :
    eval z p = ∑ s ∈ p.support, p.coeff s * s.prod fun j n => z j ^ n := eval_eq z p

/-- A polynomial with monomials of degree at least `m` vanishes to order `m`. -/
theorem MinDeg.isBigO {m : ℕ} {p : MvPolynomial σ ℝ} (hp : MinDeg m p)
    (hx : ∀ j, (fun w => x w j) =O[𝓝 0] fun w => ‖w‖ ^ 1) :
    (fun w => eval (x w) p) =O[𝓝 0] fun w => ‖w‖ ^ m := by
  simp only [eval_eq_sum_prod]
  refine IsBigO.fun_sum fun s hs => IsBigO.const_mul_left ?_ _
  exact (isBigO_monomial hx s).trans (isBigO_norm_pow (hp s (mem_support_iff.1 hs)))

/-- A polynomial with monomials of degree at least `m` at two points that agree to order `l + 1`. -/
theorem MinDeg.isBigO_sub {m l : ℕ} {p : MvPolynomial σ ℝ} (hp : MinDeg m p)
    (hx : ∀ j, (fun w => x w j) =O[𝓝 0] fun w => ‖w‖ ^ 1)
    (hy : ∀ j, (fun w => y w j) =O[𝓝 0] fun w => ‖w‖ ^ 1)
    (hxy : ∀ j, (fun w => x w j - y w j) =O[𝓝 0] fun w => ‖w‖ ^ (l + 1)) :
    (fun w => eval (x w) p - eval (y w) p) =O[𝓝 0] fun w => ‖w‖ ^ (m + l) := by
  simp only [eval_eq_sum_prod, ← Finset.sum_sub_distrib, ← mul_sub]
  refine IsBigO.fun_sum fun s hs => IsBigO.const_mul_left ?_ _
  have h1 := hp s (mem_support_iff.1 hs)
  exact (isBigO_monomial_sub hx hy hxy s).trans (isBigO_norm_pow (by omega))

end Basic

section Poly

variable {σ : Type} [Fintype σ]

theorem isBigO_coord (j : σ) :
    (fun w : σ → ℝ => w j) =O[𝓝 0] fun w => ‖w‖ ^ 1 := by
  refine IsBigO.of_bound 1 (Eventually.of_forall fun w => ?_)
  rw [pow_one, norm_norm, one_mul]
  exact norm_le_pi_norm w j

theorem eq_zero_of_isHomogeneous_of_isBigO {n : ℕ} {p : MvPolynomial σ ℝ} (hp : p.IsHomogeneous n)
    (h : (fun w => eval w p) =O[𝓝 0] fun w : σ → ℝ => ‖w‖ ^ (n + 1)) : p = 0 := by
  refine MvPolynomial.funext fun w => ?_
  rw [map_zero]
  obtain ⟨C, hC⟩ := h.bound
  have h1 : Tendsto (fun t : ℝ => t • w) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun t : ℝ => t • w) (𝓝 0) (𝓝 ((0 : ℝ) • w)) :=
      (continuous_id.smul continuous_const).tendsto 0
    rw [zero_smul] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have h3 : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖eval w p‖ ≤ C * ‖w‖ ^ (n + 1) * t := by
    filter_upwards [h1.eventually hC, self_mem_nhdsWithin] with t ht ht0
    have ht0' : (0 : ℝ) < t := ht0
    rw [hp.eval_smul, norm_mul, norm_pow, norm_pow, norm_norm, norm_smul,
      Real.norm_of_nonneg ht0'.le, mul_pow, pow_succ t] at ht
    have h4 : 0 < t ^ n := by positivity
    refine le_of_mul_le_mul_left (ht.trans (le_of_eq ?_)) h4
    ring
  have h5 : Tendsto (fun t : ℝ => C * ‖w‖ ^ (n + 1) * t) (𝓝[>] 0) (𝓝 0) := by
    have h6 : Tendsto (fun t : ℝ => C * ‖w‖ ^ (n + 1) * t) (𝓝 0) (𝓝 (C * ‖w‖ ^ (n + 1) * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at h6
    exact h6.mono_left nhdsWithin_le_nhds
  exact norm_le_zero_iff.1 (ge_of_tendsto h5 h3)

/-- A polynomial that vanishes to order `m` has only monomials of degree at least `m`. -/
theorem minDeg_of_isBigO {m : ℕ} {p : MvPolynomial σ ℝ}
    (h : (fun w => eval w p) =O[𝓝 0] fun w : σ → ℝ => ‖w‖ ^ m) : MinDeg m p := by
  have h1 : ∀ n < m, homogeneousComponent n p = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      refine eq_zero_of_isHomogeneous_of_isBigO (homogeneousComponent_isHomogeneous n p) ?_
      have h2 : MinDeg (n + 1) (p - homogeneousComponent n p) := by
        intro s hs
        rw [coeff_sub_apply, coeff_homogeneousComponent] at hs
        by_contra h3
        rcases (by omega : s.degree = n ∨ s.degree < n) with h4 | h4
        · rw [ite_eq_left h4, sub_self] at hs
          exact hs rfl
        · rw [ite_eq_right h4.ne, sub_zero] at hs
          have h5 := congrArg (fun q : MvPolynomial σ ℝ => q.coeff s) (ih _ h4 (by omega))
          simp only [coeff_homogeneousComponent, ite_true, AddMonoidAlgebra.coeff_zero,
              FunLike.coe_zero, Pi.zero_apply] at h5
          exact hs h5
      have h3 := h2.isBigO (x := fun w : σ → ℝ => w) isBigO_coord
      refine ((h.trans (isBigO_norm_pow hn)).sub h3).congr_left fun w => ?_
      rw [map_sub]
      ring
  intro s hs
  by_contra h2
  have h3 := congrArg (fun q : MvPolynomial σ ℝ => q.coeff s) (h1 s.degree (by omega))
  simp only [coeff_homogeneousComponent, ite_true, AddMonoidAlgebra.coeff_zero, FunLike.coe_zero,
      Pi.zero_apply] at h3
  exact hs h3

/-- If all partial derivatives of `T` vanish to order `m`, then they agree to order `m + 1` with
those of the homogeneous part of degree `m + 1`. -/
theorem isBigO_pderiv_sub_component {m : ℕ} {T : MvPolynomial σ ℝ}
    (h : ∀ j, (fun w => eval w (pderiv j T)) =O[𝓝 0] fun w : σ → ℝ => ‖w‖ ^ m) (j : σ) :
    (fun w => eval w (pderiv j T) - eval w (pderiv j (homogeneousComponent (m + 1) T)))
      =O[𝓝 0] fun w : σ → ℝ => ‖w‖ ^ (m + 1) := by
  classical
  have h1 : ∀ s, T.coeff s ≠ 0 → s ≠ 0 → m + 1 ≤ s.degree := by
    intro s hs hs0
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hs0
    rw [FunLike.coe_zero, Pi.zero_apply] at hi
    have h2 : s - Finsupp.single i 1 + Finsupp.single i 1 = s := by
      refine tsub_add_cancel_of_le ?_
      rw [Finsupp.single_le_iff]
      omega
    have h3 := minDeg_of_isBigO (h i) (s - Finsupp.single i 1) (by
      rw [coeff_pderiv, h2]
      exact mul_ne_zero hs (by positivity))
    have h4 := congrArg Finsupp.degree h2
    rw [map_add, Finsupp.degree_single] at h4
    omega
  have h2 : MinDeg (m + 2) (T - C (T.coeff 0) - homogeneousComponent (m + 1) T) := by
    intro s hs
    rw [coeff_sub_apply, coeff_sub_apply, coeff_homogeneousComponent, coeff_C] at hs
    by_cases h0 : s = 0
    · subst h0
      simp at hs
    rw [ite_eq_right h0, sub_zero] at hs
    by_cases h3 : s.degree = m + 1
    · rw [ite_eq_left h3, sub_self] at hs
      exact absurd rfl hs
    · rw [ite_eq_right h3, sub_zero] at hs
      have := h1 s hs h0
      omega
  refine ((h2.pderiv j).isBigO (x := fun w : σ → ℝ => w) isBigO_coord).congr_left fun w => ?_
  simp only [map_sub, pderiv_C, sub_zero]

theorem fderiv_eval_single [DecidableEq σ] (p : MvPolynomial σ ℝ) (w : σ → ℝ) (j : σ) :
    fderiv ℝ (fun w : σ → ℝ => eval w p) w (Pi.single j 1) = eval w (pderiv j p) := by
  have h1 := hasFDerivAt_eval_mvPolynomial p w
  rw [h1.fderiv]
  simp [Pi.single_apply]

theorem norm_single_one [DecidableEq σ] (j : σ) : ‖(Pi.single j (1 : ℝ) : σ → ℝ)‖ = 1 := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_) ?_
  · rw [Pi.single_apply]
    split_ifs <;> simp
  · simpa using norm_le_pi_norm (Pi.single j (1 : ℝ) : σ → ℝ) j

/-- The partial derivatives of a smooth function that vanishes to order `k + 1`. -/
theorem isBigO_fderiv_single [DecidableEq σ] {k : ℕ} {F : (σ → ℝ) → ℝ} (hF : ContDiffAt ℝ ∞ F 0)
    (h : F =O[𝓝 0] fun w => ‖w‖ ^ (k + 1)) (j : σ) :
    (fun w => fderiv ℝ F w (Pi.single j 1)) =O[𝓝 0] fun w => ‖w‖ ^ k := by
  have h0 : F 0 = 0 := IsBigO.eq_zero_of_norm_pow (n := k + 1) (by simpa using h) (by omega)
  obtain ⟨T, -, h1, h2⟩ := exists_jet k F (contDiffAt_infty.1 hF (k + 1)) h0
  have h3 : MinDeg (k + 1) T := minDeg_of_isBigO ((h.sub h1).congr_left fun w => by ring)
  have h4 := (h3.pderiv j).isBigO (x := fun w : σ → ℝ => w) isBigO_coord
  refine ((h2 _ (norm_single_one j)).add h4).congr_left fun w => ?_
  rw [fderiv_eval_single]
  ring

end Poly

section Smooth

/-- The derivative of a smooth map that vanishes to order `k + 1` vanishes to order `k`. -/
theorem isBigO_fderiv {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {k : ℕ} {F : E → G} (hF : ContDiffAt ℝ ∞ F 0) (h : F =O[𝓝 0] fun w => ‖w‖ ^ (k + 1)) :
    fderiv ℝ F =O[𝓝 0] fun w => ‖w‖ ^ k := by
  classical
  let eE : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let eG : G ≃L[ℝ] (Fin (Module.finrank ℝ G) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let F' : (Fin (Module.finrank ℝ E) → ℝ) → Fin (Module.finrank ℝ G) → ℝ :=
    fun w => eG (F (eE.symm w))
  have hF' : ContDiffAt ℝ ∞ F' 0 := by
    refine eG.contDiff.contDiffAt.comp _ (ContDiffAt.comp _ ?_ eE.symm.contDiff.contDiffAt)
    rwa [map_zero]
  have hsymm : Tendsto eE.symm (𝓝 0) (𝓝 0) := by
    simpa using eE.symm.continuous.tendsto 0
  have hE : Tendsto eE (𝓝 0) (𝓝 0) := by simpa using eE.continuous.tendsto 0
  have hO : F' =O[𝓝 0] fun w => ‖w‖ ^ (k + 1) := by
    have h1 : F' =O[𝓝 0] fun w => F (eE.symm w) :=
      ContinuousLinearMap.isBigO_comp (eG : G →L[ℝ] (Fin (Module.finrank ℝ G) → ℝ))
          (fun w => F (eE.symm w)) _
    refine h1.trans ((h.comp_tendsto hsymm).trans ?_)
    exact ((eE.symm : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E).isBigO_id _).norm_norm.pow _
  have h2 : ∀ j i, (fun w => fderiv ℝ F' w (Pi.single j 1) i) =O[𝓝 0] fun w => ‖w‖ ^ k := by
    intro j i
    have h3 : ContDiffAt ℝ ∞ (fun w => F' w i) 0 := contDiffAt_pi.1 hF' i
    refine (isBigO_fderiv_single h3 (isBigO_pi.1 hO i) j).congr' ?_ EventuallyEq.rfl
    filter_upwards [(contDiffAt_infty.1 hF' 1).eventually (by simp)] with w hw
    have h4 := hasFDerivAt_pi'.1 (hw.differentiableAt (by simp)).hasFDerivAt i
    rw [h4.fderiv]
    rfl
  have h3 : fderiv ℝ F' =O[𝓝 0] fun w => ‖w‖ ^ k := by
    have h4 : (fun w => ∑ j, ‖fderiv ℝ F' w (Pi.single j 1)‖) =O[𝓝 0] fun w => ‖w‖ ^ k :=
      IsBigO.fun_sum fun j _ => (isBigO_pi.2 fun i => h2 j i).norm_left
    refine (IsBigO.of_bound 1 (Eventually.of_forall fun w => ?_)).trans h4
    rw [one_mul, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      fun v => ?_
    have h5 : v = ∑ j, v j • (Pi.single j (1 : ℝ) : Fin (Module.finrank ℝ E) → ℝ) := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [h5, map_sum]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [map_smul, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _)
  have h4 : (fun z => ((eG.symm : (Fin (Module.finrank ℝ G) → ℝ) →L[ℝ] G).comp
      (fderiv ℝ F' (eE z))).comp (eE : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ)))
      =O[𝓝 0] fun z => ‖z‖ ^ k := by
    have h5 : (fun z => ((eG.symm : (Fin (Module.finrank ℝ G) → ℝ) →L[ℝ] G).comp
        (fderiv ℝ F' (eE z))).comp (eE : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ)))
        =O[𝓝 0] fun z => fderiv ℝ F' (eE z) := by
      refine IsBigO.of_bound (‖(eG.symm : (Fin (Module.finrank ℝ G) → ℝ) →L[ℝ] G)‖ *
          ‖(eE : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))‖)
        (Eventually.of_forall fun z => ?_)
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      refine (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _)
        (norm_nonneg _)).trans (le_of_eq ?_)
      ring
    refine h5.trans ((h3.comp_tendsto hE).trans ?_)
    exact ((eE : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ)).isBigO_id _).norm_norm.pow _
  refine h4.congr' ?_ EventuallyEq.rfl
  filter_upwards [(contDiffAt_infty.1 hF 1).eventually (by simp)] with z hz
  have h5 : HasFDerivAt F (fderiv ℝ F (eE.symm (eE z))) (eE.symm (eE z)) := by
    rw [eE.symm_apply_apply]
    exact (hz.differentiableAt (by simp)).hasFDerivAt
  have h6 : HasFDerivAt F'
      ((eG : G →L[ℝ] (Fin (Module.finrank ℝ G) → ℝ)).comp ((fderiv ℝ F (eE.symm (eE z))).comp
      (eE.symm : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E))) (eE z) :=
    (eG.hasFDerivAt.comp _ (h5.comp _ eE.symm.hasFDerivAt))
  rw [h6.fderiv]
  ext v
  simp

/-- All derivatives through order `k` of a smooth map that vanishes to order `k + 1` are zero. -/
theorem iteratedFDeriv_eq_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (k : ℕ) : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {F : E → G}, ContDiffAt ℝ ∞ F 0 →
    F =O[𝓝 0] (fun w => ‖w‖ ^ (k + 1)) → ∀ i ≤ k, iteratedFDeriv ℝ i F 0 = 0 := by
  induction k with
  | zero =>
    intro G _ _ _ F hF h i hi
    obtain rfl : i = 0 := by omega
    have h0 : F 0 = 0 := IsBigO.eq_zero_of_norm_pow (n := 1) (by simpa using h) (by omega)
    ext v
    simpa using h0
  | succ k ih =>
    intro G _ _ _ F hF h i hi
    rcases i with - | i
    · have h0 : F 0 = 0 := IsBigO.eq_zero_of_norm_pow (n := k + 1 + 1) (by simpa using h) (by omega)
      ext v
      simpa using h0
    · have h1 := ih (hF.fderiv_right (m := ∞) (by simp)) (isBigO_fderiv hF h) i (by omega)
      rw [← norm_eq_zero, ← norm_iteratedFDeriv_fderiv, h1, norm_zero]

/-- A germ is its linear part up to second order. -/
theorem isBigO_sub_fderiv {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E → G} (hF : ContDiffAt ℝ ∞ F 0) (h0 : F 0 = 0) :
    (fun w => F w - fderiv ℝ F 0 w) =O[𝓝 0] fun w => ‖w‖ ^ 2 := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ F) 0 :=
    (hF.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  obtain ⟨C, hC⟩ := h1.isBigO_sub.bound
  have h2 := (contDiffAt_infty.1 hF 1).eventually (by simp)
  obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff_ball.1 (hC.and h2)
  refine IsBigO.of_bound C ?_
  filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with w hw
  have hsub : ∀ z ∈ Metric.closedBall (0 : E) ‖w‖, z ∈ Metric.ball (0 : E) δ := fun z hz => by
    rw [mem_ball_zero_iff] at hw ⊢
    exact (mem_closedBall_zero_iff.1 hz).trans_lt hw
  have hC0 : 0 ≤ C ∨ w = 0 := by
    by_contra h
    push Not at h
    have h4 := (h3 w hw).1
    have h5 : 0 < ‖w - 0‖ := by rw [sub_zero]; exact norm_pos_iff.2 h.2
    have h6 := (norm_nonneg _).trans h4
    nlinarith
  rcases hC0 with hC0 | rfl
  swap
  · simp [h0]
  have h4 := (convex_closedBall (0 : E) ‖w‖).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := F)
    (φ := fderiv ℝ F 0) (C := C * ‖w‖) (x := 0) (y := w)
    (fun z hz => ((h3 z (hsub z hz)).2).differentiableAt (by simp))
    (fun z hz => by
      refine (h3 z (hsub z hz)).1.trans ?_
      rw [sub_zero]
      exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hz) hC0)
    (Metric.mem_closedBall_self (norm_nonneg _)) (by simp)
  rw [h0, sub_zero, sub_zero] at h4
  refine h4.trans (le_of_eq ?_)
  rw [norm_pow, norm_norm]
  ring

/-- A germ with `F 0 = 0` vanishes to first order. -/
theorem isBigO_one {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E → G} (hF : ContDiffAt ℝ ∞ F 0) (h0 : F 0 = 0) :
    F =O[𝓝 0] fun w => ‖w‖ ^ 1 := by
  have h1 := (hF.differentiableAt (by simp)).isBigO_sub
  simp only [h0, sub_zero] at h1
  simpa using h1.norm_right

end Smooth

end ContactRigidity
