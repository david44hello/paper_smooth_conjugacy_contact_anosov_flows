-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Local.Model
public import ContactRigidity.Defs.Anosov
public import ContactRigidity.Analysis.UniformBound

/-!
# Taylor polynomials with control of the gradient, and Legendrian graphs

A function of class `C^(N+1)` near `0` has a polynomial jet of order `N` that approximates the
function to order `N + 1` and the gradient to order `N`. A Legendrian disc that is transverse to
the fibres is the graph of the gradient of a potential.
-/

@[expose] public section

open MvPolynomial Filter Topology Metric Set
open scoped Nat

namespace ContactRigidity

section Line

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The derivatives of `f` along a line. -/
theorem hasDerivAt_line {k j : ℕ} (hj : j < k) {f : E → F} {y v : E} {t : ℝ}
    (hf : ContDiffAt ℝ k f (y + t • v)) :
    HasDerivAt (fun t : ℝ => iteratedFDeriv ℝ j f (y + t • v) fun _ => v)
      (iteratedFDeriv ℝ (j + 1) f (y + t • v) fun _ => v) t := by
  have h4 : HasFDerivAt (iteratedFDeriv ℝ j f) (fderiv ℝ (iteratedFDeriv ℝ j f) (y + t • v))
      (y + t • v) :=
    (hf.differentiableAt_iteratedFDeriv (by exact_mod_cast hj)).hasFDerivAt
  have h5 : HasDerivAt (fun t : ℝ => y + t • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add y
  exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => E) F
    (fun _ => v)).hasFDerivAt).comp_hasDerivAt t (h4.comp_hasDerivAt t h5)

/-- The iterated derivatives are bounded near a point. -/
theorem exists_ball_bound {k : ℕ} {f : E → F} {x : E} (hf : ContDiffAt ℝ k f x) :
    ∃ δ > 0, ∃ M, 0 ≤ M ∧ ∀ y ∈ ball x δ, ContDiffAt ℝ k f y ∧ ‖iteratedFDeriv ℝ k f y‖ ≤ M := by
  have h1 : ContinuousAt (iteratedFDeriv ℝ k f) x := by
    have h2 := hf.iteratedFDeriv_right (m := 0) (i := k) (by simp)
    exact h2.continuousAt
  have h2 : ∀ᶠ y in 𝓝 x, ‖iteratedFDeriv ℝ k f y‖ ≤ ‖iteratedFDeriv ℝ k f x‖ + 1 := by
    filter_upwards [h1.norm.eventually_lt_const (lt_add_one _)] with y hy using hy.le
  obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff_ball.1 ((hf.eventually (by simp)).and h2)
  exact ⟨δ, hδ, _, by positivity, h3⟩

end Line

variable {ι : Type} [Fintype ι]

/-- The Taylor polynomial of order `N` at `0`. -/
noncomputable def taylorPoly (N : ℕ) (f : (ι → ℝ) → ℝ) : MvPolynomial ι ℝ := by
  classical
  exact ∑ j ∈ Finset.range (N + 1), ∑ r : Fin j → ι,
    C ((j ! : ℝ)⁻¹ * iteratedFDeriv ℝ j f 0 fun l => Pi.single (r l) 1) * ∏ l, X (r l)

theorem eval_taylorPoly (N : ℕ) (f : (ι → ℝ) → ℝ) (y : ι → ℝ) :
    eval y (taylorPoly N f) = ∑ j ∈ Finset.range (N + 1),
      ((1 : ℝ) ^ j / (j ! : ℝ)) • iteratedFDeriv ℝ j f 0 fun _ => y := by
  classical
  simp only [taylorPoly, map_sum, map_mul, eval_C, map_prod, eval_X]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : (fun _ : Fin j => y) = fun _ => ∑ i, y i • (Pi.single i (1 : ℝ) : ι → ℝ) := by
    funext l
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [h1, ContinuousMultilinearMap.map_sum, one_pow, one_div, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ]
  simp only [smul_eq_mul]
  ring

theorem contDiff_eval_mvPolynomial {n : WithTop ℕ∞} (p : MvPolynomial ι ℝ) :
    ContDiff ℝ n fun y : ι → ℝ => eval y p := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).contDiff

theorem hasFDerivAt_eval_mvPolynomial (p : MvPolynomial ι ℝ) (y : ι → ℝ) :
    HasFDerivAt (fun y : ι → ℝ => eval y p)
      (∑ i, eval y (pderiv i p) • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) y := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasFDerivAt_const a y
  | add p q hp hq =>
    have h1 := hp.add hq
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    exact h1
  | mul_X p i hp =>
    have h1 := hp.mul (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).hasFDerivAt
    simp only [map_mul, eval_X]
    refine h1.congr_fderiv ?_
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X, add_smul,
      Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj.symm, map_zero, mul_zero, zero_smul]
    · simp

theorem exists_jet (N : ℕ) (f : (ι → ℝ) → ℝ) (hf : ContDiffAt ℝ (N + 1 : ℕ) f 0) (hf0 : f 0 = 0) :
    ∃ jet : MvPolynomial ι ℝ, constantCoeff jet = 0 ∧
      ((fun y => f y - eval y jet) =O[𝓝 0] fun y => ‖y‖ ^ (N + 1)) ∧
      ∀ v : ι → ℝ, ‖v‖ = 1 → (fun y => fderiv ℝ f y v - fderiv ℝ (fun y => eval y jet) y v) =O[𝓝 0]
        fun y => ‖y‖ ^ N := by
  classical
  refine ⟨taylorPoly N f, ?_, ?_⟩
  · rw [← MvPolynomial.eval_zero', eval_taylorPoly, Finset.sum_range_succ']
    simp only [Nat.factorial_zero, pow_zero, Nat.cast_one, div_one, one_smul,
      iteratedFDeriv_zero_apply, hf0, add_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [ContinuousMultilinearMap.map_coord_zero _ (0 : Fin (j + 1)) (by ext; rfl), smul_zero]
  have hbig : (fun y => f y - eval y (taylorPoly N f)) =O[𝓝 0] fun y => ‖y‖ ^ (N + 1) := by
    obtain ⟨δ, hδ, M, hM, h1⟩ := exists_ball_bound hf
    refine Asymptotics.IsBigO.of_bound M ?_
    filter_upwards [ball_mem_nhds 0 hδ] with y hy
    have hyt : ∀ t ∈ Icc (0 : ℝ) 1, 0 + t • y ∈ ball (0 : ι → ℝ) δ := fun t ht => by
      rw [zero_add, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (mem_ball_zero_iff.1 hy)
    have h2 := taylor_family_le (r := 1) (M := M * ‖y‖ ^ (N + 1)) zero_le_one (by positivity)
        (N + 1)
      (fun j t => iteratedFDeriv ℝ j f (0 + t • y) fun _ => y)
      (fun j hj t ht => (hasDerivAt_line hj (h1 _ (hyt t ht)).1).hasDerivWithinAt)
      (fun t ht => by
        refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact mul_le_mul_of_nonneg_right (h1 _ (hyt t ht)).2 (by positivity)) 1
            ⟨zero_le_one, le_rfl⟩
    simp only [one_smul, zero_add, zero_smul, iteratedFDeriv_zero_apply, one_pow, mul_one] at h2
    rw [eval_taylorPoly, Real.norm_of_nonneg (pow_nonneg (norm_nonneg y) _)]
    simpa using h2
  refine ⟨hbig, fun v hv => ?_⟩
  set P : (ι → ℝ) → ℝ := fun y => eval y (taylorPoly N f) with hP
  have hPs : ContDiff ℝ (N + 1 : ℕ) P := by
    rw [hP]
    exact contDiff_eval_mvPolynomial _
  have hh : ContDiffAt ℝ (N + 1 : ℕ) (fun y => f y - P y) 0 := hf.sub hPs.contDiffAt
  obtain ⟨δ, hδ, M, hM, h1⟩ := exists_ball_bound hh
  obtain ⟨K, hK0, hK⟩ := hbig.exists_nonneg
  obtain ⟨δ', hδ', h2⟩ := Metric.eventually_nhds_iff_ball.1 (Asymptotics.isBigOWith_iff.1 hK)
  obtain ⟨W, hW, hW'⟩ := exists_first_derivative_const (N + 1) (by omega)
  have hfd : ∀ y ∈ ball (0 : ι → ℝ) δ, fderiv ℝ (fun y => f y - P y) y v =
      fderiv ℝ (fun y => f y - P y) y v := fun _ _ => rfl
  have hfsub : ∀ᶠ y in 𝓝 (0 : ι → ℝ), fderiv ℝ f y v - fderiv ℝ P y v =
      fderiv ℝ (fun y => f y - P y) y v := by
    filter_upwards [hf.eventually (by simp)] with y hy
    rw [fderiv_fun_sub (hy.differentiableAt (by simp)) (hPs.contDiffAt.differentiableAt (by simp))]
    rfl
  refine Asymptotics.IsBigO.congr' ?_ (hfsub.mono fun _ h => h.symm) EventuallyEq.rfl
  refine Asymptotics.IsBigO.of_bound (W * (K * 2 ^ (N + 1) + M)) ?_
  have hr : 0 < min δ δ' / 2 := by positivity
  filter_upwards [ball_mem_nhds 0 hr] with y hy
  rw [mem_ball_zero_iff] at hy
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg y) _)]
  rcases eq_or_ne y 0 with rfl | hy0
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · have h3 := (h1 0 (mem_ball_self hδ)).2
      have h4 : ‖fderiv ℝ (fun y => f y - P y) 0 v‖ ≤ M := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        rw [hv, mul_one]
        simpa [norm_iteratedFDeriv_one] using h3
      refine h4.trans ?_
      rw [pow_zero, mul_one]
      have h5 : 0 ≤ K * 2 ^ (0 + 1) := by positivity
      nlinarith
    · have h3 : HasFDerivAt (fun y => f y - P y) (0 : (ι → ℝ) →L[ℝ] ℝ) 0 :=
        Asymptotics.IsBigO.hasFDerivAt (n := N + 1) (by simpa using hbig) (by omega)
      rw [h3.fderiv]
      simp only [_root_.zero_apply, norm_zero]
      positivity
  have hypos : 0 < ‖y‖ := norm_pos_iff.2 hy0
  have hball : ∀ t ∈ Icc (0 : ℝ) ‖y‖, ‖y + t • v‖ ≤ 2 * ‖y‖ := fun t ht => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, hv, mul_one, Real.norm_of_nonneg ht.1]
    linarith [ht.2]
  have hlt : ∀ t ∈ Icc (0 : ℝ) ‖y‖, ‖y + t • v‖ < min δ δ' := fun t ht => by
    linarith [hball t ht]
  have h3 := hW' ℝ ‖y‖ (K * (2 * ‖y‖) ^ (N + 1)) M hypos (by positivity) hM
    (fun j t => iteratedFDeriv ℝ j (fun y => f y - P y) (y + t • v) fun _ => v)
    (fun j hj t ht => (hasDerivAt_line hj (h1 _ (mem_ball_zero_iff.2
      ((hlt t ht).trans_le (min_le_left _ _)))).1).hasDerivWithinAt)
    (fun t ht => by
      rw [iteratedFDeriv_zero_apply]
      refine (h2 _ (mem_ball_zero_iff.2 ((hlt t ht).trans_le (min_le_right _ _)))).trans ?_
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      gcongr
      exact hball t ht)
    (fun t ht => by
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      simp only [hv, Finset.prod_const_one, mul_one]
      exact (h1 _ (mem_ball_zero_iff.2 ((hlt t ht).trans_le (min_le_left _ _)))).2)
  simp only [zero_smul, add_zero, iteratedFDeriv_one_apply, Nat.add_sub_cancel] at h3
  refine h3.trans (le_of_eq ?_)
  rw [mul_pow, pow_succ ‖y‖]
  field_simp

omit [Fintype ι] in
theorem constantCoeff_pderiv_eq (i : ι) (p : MvPolynomial ι ℝ) :
    constantCoeff (pderiv i p) = p.coeff (Finsupp.single i 1) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [pderiv_monomial, constantCoeff_monomial, coeff_monomial]
    by_cases h : s = Finsupp.single i 1
    · subst h; simp
    · rw [ite_eq_right (Ne.symm h)]
      split_ifs with h1
      · have h2 : s i = 0 := by
          by_contra h3
          refine h ?_
          ext j
          have h4 := DFunLike.congr_fun h1 j
          have h5 := DFunLike.congr_fun h1 i
          simp only [Finsupp.tsub_apply, Finsupp.single_apply, FunLike.coe_zero, Pi.zero_apply,
            ite_true] at h4 h5 ⊢
          split_ifs at h4 ⊢ with h6
          · subst h6; omega
          · simpa using h4
        simp [h2]
      · rfl
  | add p q hp hq => rw [map_add, map_add, hp, hq]; rfl

/-- The linear coefficients of the jet are the gradient at `0`. -/
theorem PotentialGerm.linPart_jet {N : ℕ} (hN : 1 ≤ N) (G : PotentialGerm ι N) :
    linPart G.jet = G.grad 0 := by
  ext i
  have h1 := Asymptotics.IsBigO.eq_zero_of_norm_pow (x₀ := (0 : ι → ℝ))
    (by simpa using G.grad_jet i) (by omega : N ≠ 0)
  have h2 : eval (0 : ι → ℝ) (pderiv i G.jet) = G.jet.coeff (Finsupp.single i 1) := by
    rw [← constantCoeff_pderiv_eq, ← MvPolynomial.eval_zero']
    rfl
  rw [h2, sub_eq_zero] at h1
  exact h1.symm

/-- A Legendrian disc `(z, s, u)`, `dz = u · ds`, that is transverse to the fibre `s = 0`, is near
its centre the graph of a potential germ. -/
theorem exists_potentialGerm {d : ℕ} (N : ℕ) {z : Model d → ℝ} {s u : Model d → Fin d → ℝ}
    (hz : ContDiffAt ℝ (N + 2 : ℕ) z 0) (hs : ContDiffAt ℝ (N + 2 : ℕ) s 0)
    (hu : ContDiffAt ℝ (N + 2 : ℕ) u 0)
    (hform : ∀ᶠ t in 𝓝 0, ∀ v, fderiv ℝ z t v = ∑ i, u t i * fderiv ℝ s t v i)
    (hz0 : z 0 = 0) (hs0 : s 0 = 0) (hbij : Function.Bijective (fderiv ℝ s 0)) :
    ∃ G : PotentialGerm (Fin d) N, G.grad 0 = u 0 ∧
      (∀ᶠ t in 𝓝 0, u t = G.grad (s t) ∧ z t = G.val (s t)) ∧
      ∀ r > 0, ∀ᶠ y in 𝓝 0, ∃ t, ‖t‖ < r ∧ s t = y ∧ u t = G.grad y ∧ z t = G.val y := by
  let s' : Model d ≃L[ℝ] (Fin d → ℝ) := ContinuousLinearEquiv.ofBijective (fderiv ℝ s 0)
    (LinearMap.ker_eq_bot.2 hbij.1) (LinearMap.range_eq_top.2 hbij.2)
  have hn : ((N + 2 : ℕ) : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (by omega : N + 2 ≠ 0)
  have hni : ((N + 2 : ℕ) : WithTop ℕ∞) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_injective.ne (ENat.natCast_ne_top _)
  have hs' : HasFDerivAt s (s' : Model d →L[ℝ] (Fin d → ℝ)) 0 := by
    have h1 := (hs.differentiableAt hn).hasFDerivAt
    exact h1
  let e := hs.toOpenPartialHomeomorph s hs' hn
  have he : ∀ t, e t = s t := fun _ => rfl
  have h0e : (0 : Model d) ∈ e.source := hs.mem_toOpenPartialHomeomorph_source hs' hn
  have h0t : (0 : Fin d → ℝ) ∈ e.target := by
    have h1 := e.map_source h0e
    rwa [he, hs0] at h1
  set σ : (Fin d → ℝ) → Model d := fun y => e.symm y with hσ
  have hσ0 : σ 0 = 0 := by
    have h1 := e.left_inv h0e
    rwa [he, hs0] at h1
  have hσs : ContDiffAt ℝ (N + 2 : ℕ) σ 0 := by
    have h1 := hs.to_localInverse hs' hn
    rwa [hs0] at h1
  have hright : ∀ᶠ y in 𝓝 (0 : Fin d → ℝ), s (σ y) = y := e.eventually_right_inverse h0t
  have hleft : ∀ᶠ t in 𝓝 (0 : Model d), σ (s t) = t := e.eventually_left_inverse h0e
  have hσt : Tendsto σ (𝓝 0) (𝓝 0) := by
    have h1 := hσs.continuousAt.tendsto
    rwa [hσ0] at h1
  have hz' : ContDiffAt ℝ (N + 2 : ℕ) (z ∘ σ) 0 := ContDiffAt.comp 0 (by rwa [hσ0]) hσs
  have hu' : ContDiffAt ℝ (N + 2 : ℕ) (u ∘ σ) 0 := ContDiffAt.comp 0 (by rwa [hσ0]) hσs
  have hgrad : ∀ᶠ y in 𝓝 (0 : Fin d → ℝ), HasFDerivAt (z ∘ σ)
      (∑ i, (u ∘ σ) y i • (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ)) y := by
    have ev : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : Model d → G},
        ContDiffAt ℝ (N + 2 : ℕ) f 0 → ∀ᶠ y in 𝓝 (0 : Fin d → ℝ), DifferentiableAt ℝ f (σ y) :=
      fun hf => hσt.eventually ((hf.eventually hni).mono fun _ h => h.differentiableAt hn)
    filter_upwards [ev hz, ev hs, (hσs.eventually hni), hright.eventually_nhds,
      hσt.eventually hform] with y h1 h2 h3 h4 h5
    have h6 := h3.differentiableAt hn
    have h7 : (fderiv ℝ s (σ y)).comp (fderiv ℝ σ y) = ContinuousLinearMap.id ℝ _ :=
      (h2.hasFDerivAt.comp y h6.hasFDerivAt).unique ((hasFDerivAt_id y).congr_of_eventuallyEq h4)
    refine (h1.hasFDerivAt.comp y h6.hasFDerivAt).congr_fderiv ?_
    ext v
    have h8 : fderiv ℝ s (σ y) (fderiv ℝ σ y v) = v := DFunLike.congr_fun h7 v
    rw [ContinuousLinearMap.comp_apply, h5, h8]
    simp
  obtain ⟨jet, hj0, hj1, hj2⟩ := exists_jet N (z ∘ σ)
    (hz'.of_le (by exact_mod_cast (by omega : N + 1 ≤ N + 2))) (by simp [hσ0, hz0])
  let G : PotentialGerm (Fin d) N :=
    { val := z ∘ σ
      grad := u ∘ σ
      jet := jet
      hasGrad := hgrad
      grad_lipschitz := by
        obtain ⟨K, t, ht, hK⟩ := (hu'.of_le
          (by exact_mod_cast (by omega : 1 ≤ N + 2) : (1 : WithTop ℕ∞) ≤ _)).exists_lipschitzOnWith
        refine ⟨K, ?_⟩
        filter_upwards [prod_mem_nhds ht ht] with p hp
        exact hK.norm_sub_le hp.1 hp.2
      val_zero := by simp [hσ0, hz0]
      jet_zero := hj0
      val_jet := hj1
      grad_jet := fun i => by
        have h1 : ‖(Pi.single i (1 : ℝ) : Fin d → ℝ)‖ = 1 := by
          refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_) ?_
          · rw [Pi.single_apply]
            split_ifs <;> simp
          · simpa using norm_le_pi_norm (Pi.single i (1 : ℝ) : Fin d → ℝ) i
        refine (hj2 (Pi.single i 1) h1).congr' ?_ EventuallyEq.rfl
        filter_upwards [hgrad] with y hy
        rw [hy.fderiv, (hasFDerivAt_eval_mvPolynomial jet y).fderiv]
        simp [Pi.single_apply] }
  refine ⟨G, by simp [G, hσ0], ?_, fun r hr => ?_⟩
  · filter_upwards [hleft] with t ht
    simp [G, ht]
  · filter_upwards [hright, hσt.eventually (ball_mem_nhds 0 hr)] with y hy hy2
    exact ⟨σ y, mem_ball_zero_iff.1 hy2, hy, rfl, rfl⟩

end ContactRigidity
