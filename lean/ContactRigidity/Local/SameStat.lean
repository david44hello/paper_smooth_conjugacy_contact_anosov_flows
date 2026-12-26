-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Local.Expansion

/-!
# Equal linking times give equal stationary values

The linking times of two models have expansions in powers of `exp (-k)` whose coefficients are
exponential polynomials with unit frequencies. If the times agree for all large `k`, then these
coefficients agree for all `k`, in particular at `k = 0`, where they are the coefficients of the
formal stationary values.
-/

@[expose] public section

open MvPolynomial Filter Topology
open scoped NNReal

namespace ContactRigidity

theorem gd_zero {ι : Type} [Fintype ι] [DecidableEq ι] {g : MvPolynomial ι RSeq}
    {F : MvPolynomial ι ℝ} (h : map (evS 0) g = F) (y : ι → ℝ) : gd g 0 y = gradJ F y := by
  funext i
  rw [gd, ← pderiv_map, h]; rfl

theorem gv_zero {ι : Type} [Fintype ι] [DecidableEq ι] {g : MvPolynomial ι RSeq}
    {F : MvPolynomial ι ℝ} (h : map (evS 0) g = F) (y : ι → ℝ) : gv g 0 y = eval y F := by
  rw [gv, h]

/-- **Expansion of the linking times.** The order of the jets that is needed depends only on the
weight `B`, on the weights of the variables and on the linear part of the model. -/
theorem exists_expansion {ι : Type} [Fintype ι] [DecidableEq ι] (w₀ : ι → ℝ≥0)
    (Lam₀ : Matrix ι ι ℝ) (B : ℝ≥0) :
    ∃ N₀ : ℕ, ∀ P : LocalModel ι, P.w = w₀ → P.Lam = Lam₀ → ∃ r₁ > 0,
      ∀ N ≥ N₀, ∀ F G : PotentialGerm ι N, ∃ V : TimeRing RSeq,
      (∃ a u, IsCritMod B P.w F.jet G.jet a u ∧ critValue P.w F.jet G.jet a u = mapT V) ∧
      ∃ err : ℕ → ℝ, Negl B err ∧
        ∀ᶠ k in atTop, ∀ τ, Linked P r₁ F G 1 k τ → |τ - evT k V| ≤ err k := by
  classical
  obtain ⟨θ, C, hθ0', hθ1, hC1, hdec⟩ := LocalModel.exists_orbitDecay w₀ Lam₀
  obtain ⟨C₀, hC₀, horb'⟩ := LocalModel.orbit_estimate (ι := ι) hC1
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  have hθ0 := hθ0'.le
  obtain ⟨M, hM⟩ : ∃ M : ℕ, C₀ * θ ^ M < Real.exp (-B) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).const_mul C₀
    rw [mul_zero] at h1
    exact (h1.eventually_lt_const (Real.exp_pos _)).exists
  have hB1 : Real.exp (-(B : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 B.2)
  set q := C₀ * θ ^ M with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := hM.trans_le hB1
  have hθq : θ ^ M ≤ q := le_mul_of_one_le_left (by positivity) hC₀
  refine ⟨M, fun P hPw hPLam => ?_⟩
  obtain ⟨r₁, hP⟩ := hdec P hPw hPLam
  have horb := horb' hP
  refine ⟨r₁, hP.r_pos, fun N hN F G => ?_⟩
  obtain ⟨g, σ, D, n, hD, hg0, hJ⟩ := exists_jetSeq P F.jet F.jet_zero M
  obtain ⟨AF, ρF, hAF, hρF, hF⟩ := F.exists_bound
  obtain ⟨AG, ρG, hAG, hρG, hG⟩ := G.exists_bound
  obtain ⟨D', n', hD', hev⟩ := horb M hq1 g σ D n hD hJ AF hAF
  set Gt := P.Gs G.jet with hGt
  obtain ⟨a, u, hcrit⟩ := exists_isCritMod B P.w P.w_pos g Gt
  refine ⟨critValue P.w g Gt a u, ⟨fun i => mapT (a i), fun i => mapT (u i), ?_, ?_⟩, ?_⟩
  · have := hcrit.mapT
    rwa [hg0, P.map_Gs_zero] at this
  · rw [mapT_critValue, hg0, P.map_Gs_zero]
  -- a common bound of polynomial growth
  obtain ⟨m, hm0, hm⟩ := exists_pos_le_weights P.w P.w_pos
  obtain ⟨CU, nU, hCU, kU⟩ := P.unitSpec_U.exists_growth
  obtain ⟨Cg, ng, hCg, kg⟩ := exists_growth_poly Gt
  obtain ⟨Cd, nd, hCd, kd⟩ := exists_common_growth (α := ι) (p := fun i k z => ∀ x y : ι → ℝ,
      ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → |eval x (map (evS k) (pderiv i Gt)) -
        eval y (map (evS k) (pderiv i Gt))| ≤ z * ‖x - y‖)
    (fun i k a b hab h x y hx hy => (h x y hx hy).trans (by gcongr))
    (fun i => by
      obtain ⟨C, m, hC, h⟩ := exists_growth_poly (pderiv i Gt)
      exact ⟨C, m, hC, fun k x y hx hy => (h k x y hx hy).2⟩)
  obtain ⟨Ca, na, hCa, ka⟩ := exists_common_growth (α := ι) (p := fun i k z => |evT k (a i)| ≤ z)
    (fun _ _ _ _ h1 h2 => h2.trans h1) (fun i => evT_growth (a i))
  obtain ⟨Cu, nu, hCu, ku⟩ := exists_common_growth (α := ι) (p := fun i k z => |evT k (u i)| ≤ z)
    (fun _ _ _ _ h1 h2 => h2.trans h1) (fun i => evT_growth (u i))
  obtain ⟨L, hL, hLip⟩ := exists_lipschitz_grad G.jet
  set DK := D + CU + Cg + Cd + Ca + Cu with hDK
  set nK := n + nU + ng + nd + na + nu with hnK
  have hDK1 : 1 ≤ DK := by linarith
  have hDK0 : 0 ≤ DK := zero_le_one.trans hDK1
  let K : ℕ → ℝ := fun k => DK * (1 + (k : ℝ)) ^ nK
  have hK1 : ∀ k, 1 ≤ K k := fun k => one_le_growth hDK1 nK k
  have hK0 : ∀ k, 0 ≤ K k := fun k => zero_le_one.trans (hK1 k)
  have l1 : ∀ k : ℕ, D * (1 + (k : ℝ)) ^ n ≤ K k := fun k =>
    growth_mono (by linarith) (by linarith) (by omega) k
  have l2 : ∀ k : ℕ, CU * (1 + (k : ℝ)) ^ nU ≤ K k := fun k =>
    growth_mono (by linarith) (by linarith) (by omega) k
  have l3 : ∀ k : ℕ, Cg * (1 + (k : ℝ)) ^ ng ≤ K k := fun k =>
    growth_mono (by linarith) (by linarith) (by omega) k
  have l4 : ∀ k : ℕ, Cd * (1 + (k : ℝ)) ^ nd ≤ K k := fun k =>
    growth_mono (by linarith) (by linarith) (by omega) k
  have l5 : ∀ k : ℕ, Ca * (1 + (k : ℝ)) ^ na ≤ K k := fun k =>
    growth_mono (by linarith) (by linarith) (by omega) k
  have l6 : ∀ k : ℕ, Cu * (1 + (k : ℝ)) ^ nu ≤ K k := fun k =>
    growth_mono (by linarith) (by linarith) (by omega) k
  -- the errors
  let neg₁ : ℕ → ℝ := fun k =>
    ∑ i, |evT k (a i - aeval (dil P.w u) (pderiv i g))| +
    ∑ i, |evT k (u i - aeval (dil P.w a) (pderiv i Gt))|
  let Ω : ℕ → ℝ := fun k => D' * (1 + (k : ℝ)) ^ n' * q ^ k
  let T : ℕ → ℝ := fun k => AG * (C * C * θ ^ k) ^ M
  let ε : ℕ → ℝ := fun k => K k * (T k + L * Ω k) + neg₁ k
  have hΩ0 : ∀ k, 0 ≤ Ω k := fun k => by positivity
  have hT0 : ∀ k, 0 ≤ T k := fun k => by positivity
  have hneg0 : ∀ k, 0 ≤ neg₁ k := fun k => by positivity
  have hε1 : ∀ k, K k * (T k + L * Ω k) ≤ ε k := fun k => le_add_of_nonneg_right (hneg0 k)
  have hε2 : ∀ k, neg₁ k ≤ ε k := fun k =>
    le_add_of_nonneg_left (mul_nonneg (hK0 k) (add_nonneg (hT0 k) (mul_nonneg hL (hΩ0 k))))
  have hΩn : Negl B Ω := ⟨D', n', q, hD', hq0, hM, fun k => (abs_of_nonneg (hΩ0 k)).le⟩
  have hTn : Negl B T := by
    refine ⟨AG * (C * C) ^ M, 0, θ ^ M, by positivity, by positivity, hθq.trans_lt hM,
      fun k => ?_⟩
    rw [abs_of_nonneg (hT0 k)]
    refine le_of_eq ?_
    simp only [T]
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k M]; ring
  have hnegn : Negl B neg₁ :=
    (Negl.sum Finset.univ fun i _ => (evT_negl (hcrit.left i)).abs).add
      (Negl.sum Finset.univ fun i _ => (evT_negl (hcrit.right i)).abs)
  have hεn : Negl B ε := ((hTn.add (hΩn.const_mul L)).growth_mul (D := DK) (m := nK) hDK0
    fun k => (abs_of_nonneg (hK0 k)).le).add hnegn
  refine ⟨fun k => (T k + L * Ω k + Ω k + Fintype.card ι * Ω k) +
      4 * (1 + Fintype.card ι) * ε k,
    (((hTn.add (hΩn.const_mul L)).add hΩn).add (hΩn.const_mul _)).add (hεn.const_mul _), ?_⟩
  -- the conditions for large `k`
  have t1 : Tendsto (fun k : ℕ => C * C * θ ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_growth_mul_pow (C * C) 0 hθ0 hθ1)
  have t2 : Tendsto (fun k : ℕ => K k * Real.exp (-m) ^ k) atTop (𝓝 0) :=
    tendsto_growth_mul_pow DK nK (Real.exp_pos _).le
      (Real.exp_lt_one_iff.2 (neg_lt_zero.2 (by exact_mod_cast hm0)))
  have t3 : Tendsto Ω atTop (𝓝 0) := tendsto_growth_mul_pow D' n' hq0 hq1
  filter_upwards [hev, t1.eventually_le_const one_pos, t1.eventually_le_const hρF,
    t1.eventually_le_const hρG, t2.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    t3.eventually_le_const one_pos] with k hk h1 h2 h3 h4 h5 τ hlink
  obtain ⟨c, hc1, hc2, -, hc4, hc5, -, hc7, hc8⟩ := hlink
  have hs : ∀ j ≤ k, ‖(c j).2.1‖ ≤ r₁ := fun j hj => (norm_fst_le _).trans (hc2 j hj)
  have hu : ∀ j ≤ k, ‖(c j).2.2‖ ≤ r₁ := fun j hj => (norm_snd_le _).trans (hc2 j hj)
  have hdecay := hP.orbit k (fun j => (c j).2.1) (fun j => (c j).2.2)
    (fun j hj => ⟨hs j hj, hu j hj⟩) (fun j hj => (hc1 j hj).vStep)
  set t := C * C * θ ^ k with ht
  have hCt : C * θ ^ k ≤ t := by
    rw [ht, mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hC1
  have hu0t : ‖(c 0).2.2‖ ≤ t := ((hdecay 0 (Nat.zero_le k)).1).trans (by simpa using hCt)
  have hskt : ‖(c k).2.1‖ ≤ t := ((hdecay k le_rfl).2).trans hCt
  have hpow : ∀ y : ι → ℝ, ‖y‖ ≤ t → ‖y‖ ^ N ≤ t ^ M ∧ ‖y‖ ^ (N + 1) ≤ t ^ M := by
    intro y hy
    have hy1 : ‖y‖ ≤ 1 := hy.trans h1
    have h6 : ‖y‖ ^ M ≤ t ^ M := pow_le_pow_left₀ (norm_nonneg _) hy M
    exact ⟨(pow_le_pow_of_le_one (norm_nonneg _) hy1 hN).trans h6,
      (pow_le_pow_of_le_one (norm_nonneg _) hy1 (hN.trans (Nat.le_succ N))).trans h6⟩
  obtain ⟨f1, f2⟩ := hF (c 0).2.2 (hu0t.trans h2)
  obtain ⟨g1, g2⟩ := hG (c k).2.1 (hskt.trans h3)
  obtain ⟨o1, o2⟩ := hk c hc1 hc2
    (by
      rw [gd_zero hg0, hc4]
      exact f1.trans (mul_le_mul_of_nonneg_left (hpow _ hu0t).1 hAF))
    (by
      rw [gv_zero hg0, hc5]
      have e1 : (c 0).2.2 ⬝ᵥ (c 0).2.1 - F.val (c 0).2.2 - (c 0).2.2 ⬝ᵥ (c 0).2.1 +
          eval (c 0).2.2 F.jet = -(F.val (c 0).2.2 - eval (c 0).2.2 F.jet) := by ring
      rw [e1, abs_neg]
      exact f2.trans (mul_le_mul_of_nonneg_left (hpow _ hu0t).2 hAF))
  have hUk : ∀ x : ι → ℝ, ‖(P.U ^ k).mulVec x‖ ≤ K k * ‖x‖ := fun x =>
    (kU k x).trans (mul_le_mul_of_nonneg_right (l2 k) (norm_nonneg _))
  have huk1 : ‖(c k).2.2‖ ≤ 1 := (hu k le_rfl).trans hP.r_le
  obtain ⟨v1, v2, v3⟩ := link_value P G g (k := k) (s := (c k).2.1) (u := (c k).2.2)
    (z := (c k).1) (τ := τ) (K := K k) (Ω := Ω k) (T := T k) (L := L) hL hUk (hK0 k) hLip
    (hskt.trans h1) huk1 h5 o1 o2 hc7 hc8
    (g1.trans (mul_le_mul_of_nonneg_left (hpow _ hskt).1 hAG))
    (g2.trans (mul_le_mul_of_nonneg_left (hpow _ hskt).2 hAG))
  set Dm := scal P.w (-k) with hDm
  set w := (P.U ^ k).mulVec (c k).2.2 with hw
  have hDnorm : ∀ x : ι → ℝ, ‖Dm.mulVec x‖ ≤ Real.exp (-m) ^ k * ‖x‖ :=
    fun x => norm_scal_mulVec_le hm k x
  have hYt : ‖Dm.mulVec w‖ ≤ 1 := by
    rw [← v1]
    calc _ ≤ C * θ ^ k * ‖(c k).2.2‖ := (hP.pow k _).1
      _ ≤ C * θ ^ k * 1 := mul_le_mul_of_nonneg_left huk1 (by positivity)
      _ ≤ 1 := by rw [mul_one]; exact hCt.trans h1
  have cmp := value_compare (D := Dm) (e := Real.exp (-m) ^ k) (K := K k) (ε := ε k)
    (by positivity) (hK1 k) hDnorm h4 (g₁ := gv g k) (g₂ := gv Gt k) (d₁ := gd g k)
    (d₂ := gd Gt k)
    (fun x y hx hy => ⟨((hJ.lip k x y hx hy).1).trans
        (mul_le_mul_of_nonneg_right (l1 k) (norm_nonneg _)),
      ((hJ.lip k x y hx hy).2).trans (mul_le_mul_of_nonneg_right (l1 k) (norm_nonneg _))⟩)
    (fun x y hx hy => ⟨((kg k x y hx hy).2).trans
        (mul_le_mul_of_nonneg_right (l3 k) (norm_nonneg _)), by
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg (hK0 k) (norm_nonneg _))]
      exact fun i => (kd i k x y hx hy).trans
        (mul_le_mul_of_nonneg_right (l4 k) (norm_nonneg _))⟩)
    (a := gd g k (Dm.mulVec w)) (w := w) (a' := fun i => evT k (a i)) (w' := fun i => evT k (u i))
    (((hJ.bound k _ hYt).2.1).trans (l1 k))
    ((hUk _).trans (mul_le_of_le_one_right (hK0 k) huk1))
    (by
      rw [pi_norm_le_iff_of_nonneg (hK0 k)]
      exact fun i => (ka i k).trans (l5 k))
    (by
      rw [pi_norm_le_iff_of_nonneg (hK0 k)]
      exact fun i => (ku i k).trans (l6 k))
    (by rw [sub_self, norm_zero]; exact (hneg0 k).trans (hε2 k))
    (v2.trans (hε1 k))
    (by
      rw [pi_norm_le_iff_of_nonneg ((hneg0 k).trans (hε2 k))]
      intro i
      have e1 : evT k (a i) - gd g k (Dm.mulVec fun i => evT k (u i)) i =
          evT k (a i - aeval (dil P.w u) (pderiv i g)) := by
        rw [map_sub, evT_aeval, evT_dil]; rfl
      change |evT k (a i) - gd g k (Dm.mulVec fun i => evT k (u i)) i| ≤ ε k
      rw [e1]
      refine le_trans ?_ (hε2 k)
      refine le_trans (Finset.single_le_sum
        (f := fun i => |evT k (a i - aeval (dil P.w u) (pderiv i g))|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ i)) ?_
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => abs_nonneg _))
    (by
      rw [pi_norm_le_iff_of_nonneg ((hneg0 k).trans (hε2 k))]
      intro i
      have e1 : evT k (u i) - gd Gt k (Dm.mulVec fun i => evT k (a i)) i =
          evT k (u i - aeval (dil P.w a) (pderiv i Gt)) := by
        rw [map_sub, evT_aeval, evT_dil]; rfl
      change |evT k (u i) - gd Gt k (Dm.mulVec fun i => evT k (a i)) i| ≤ ε k
      rw [e1]
      refine le_trans ?_ (hε2 k)
      refine le_trans (Finset.single_le_sum
        (f := fun i => |evT k (u i - aeval (dil P.w a) (pderiv i Gt))|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ i)) ?_
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => abs_nonneg _))
  rw [evT_critValue]
  exact (abs_sub_le _ _ _).trans (add_le_add v3 cmp)

/-- Two elements whose values at `t = exp (-k)` agree up to negligible terms have the same
coefficients through the exponent `B`. -/
theorem coeff_eq_of_evT_isLittleO {B : ℝ≥0} (V V' : TimeRing RSeq)
    (h : (fun k : ℕ => evT k V - evT k V') =o[atTop] fun k : ℕ => Real.exp (-(B * k))) :
    ∀ b ≤ B, V.coeff b = V'.coeff b := by
  classical
  set f := V - V' with hf
  have hcf : ∀ b, f.coeff b = V.coeff b - V'.coeff b := fun b => by simp [hf]
  set S := f.coeff.support.filter (· ≤ B) with hS
  -- the part of high exponents is negligible
  let hi : TimeRing RSeq := ∑ b ∈ f.coeff.support.filter (¬ · ≤ B),
    AddMonoidAlgebra.single b (f.coeff b)
  have hhi : hi ∈ highIdeal RSeq B := by
    refine Ideal.sum_mem _ fun b hb => ?_
    intro a ha
    have hab : b ≠ a := by
      rintro rfl; exact (Finset.mem_filter.1 hb).2 ha
    simp [AddMonoidAlgebra.coeff_single, hab]
  have hsplit : ∀ k, evT k f = ∑ b ∈ S, Real.exp (-(b * k)) * evS k (f.coeff b) + evT k hi := by
    intro k
    rw [evT_eq_sum, ← Finset.sum_filter_add_sum_filter_not _ (· ≤ B)]
    congr 1
    · exact Finset.sum_congr rfl fun b _ => by rw [mul_comm, neg_mul]
    · simp only [hi, map_sum, evT_single]
  have h1 : (fun k : ℕ => ∑ b ∈ S, Real.exp (-(b * k)) * evS k (f.coeff b)) =o[atTop]
      fun k : ℕ => Real.exp (-(B * k)) := by
    refine (h.sub (evT_negl hhi).isLittleO).congr_left fun k => ?_
    rw [← map_sub, ← hf, hsplit]; ring
  have h2 := rSeq_eq_zero_of_isLittleO S B (fun b hb => (Finset.mem_filter.1 hb).2)
    (fun b => f.coeff b) h1
  intro b hb
  have h3 : f.coeff b = 0 := by
    by_cases hbs : b ∈ f.coeff.support
    · exact h2 b (Finset.mem_filter.2 ⟨hbs, hb⟩)
    · exact Finsupp.notMem_support_iff.1 hbs
  rw [hcf, sub_eq_zero] at h3
  exact h3

/-- **Lemma 3.1.** If, for all large `k`, there is a time that links a pair of plaques on both
sides, then the stationary values of the jets agree through the weight `B`. The order `N` of the
jets is large, depending on `B`, the weights and the linear parts of the two models. -/
theorem sameStat_of_linked {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] (w : ι → ℝ≥0) (Lam : Matrix ι ι ℝ) (w' : ι' → ℝ≥0) (Lam' : Matrix ι' ι' ℝ)
    (B : ℝ≥0) :
    ∃ N₀ : ℕ, ∀ (P : LocalModel ι) (P' : LocalModel ι'), P.w = w → P.Lam = Lam → P'.w = w' →
      P'.Lam = Lam' → ∃ r₀ > 0, ∀ N ≥ N₀, ∀ (F G : PotentialGerm ι N) (F' G' : PotentialGerm ι' N),
      (∀ ρ > 0, ∀ᶠ k in atTop, ∃ τ, Linked P r₀ F G ρ k τ ∧ Linked P' r₀ F' G' ρ k τ) →
      SameStat B P.w F.jet G.jet P'.w F'.jet G'.jet := by
  obtain ⟨N₁, h1⟩ := exists_expansion w Lam B
  obtain ⟨N₂, h2⟩ := exists_expansion w' Lam' B
  refine ⟨max N₁ N₂, fun P P' hw hLam hw' hLam' => ?_⟩
  obtain ⟨r₁, hr₁, h1⟩ := h1 P hw hLam
  obtain ⟨r₂, hr₂, h2⟩ := h2 P' hw' hLam'
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun N hN F G F' G' hlink => ?_⟩
  obtain ⟨V, ⟨a₀, u₀, hc, hV⟩, err, herr, he⟩ := h1 N ((le_max_left _ _).trans hN) F G
  obtain ⟨V', ⟨a₀', u₀', hc', hV'⟩, err', herr', he'⟩ := h2 N ((le_max_right _ _).trans hN) F' G'
  have hcoeff := coeff_eq_of_evT_isLittleO (B := B) V V' (by
    refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound 1 ?_)
      (herr.add herr').isLittleO
    filter_upwards [he, he', hlink 1 one_pos] with k hk hk' ⟨τ, hτ, hτ'⟩
    have b1 := hk τ (hτ.mono (min_le_left _ _) le_rfl)
    have b2 := hk' τ (hτ'.mono (min_le_right _ _) le_rfl)
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine le_trans ?_ (le_abs_self _)
    rw [abs_le] at b1 b2 ⊢
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2])
  have hmain : critValue P.w F.jet G.jet a₀ u₀ - critValue P'.w F'.jet G'.jet a₀' u₀' ∈
      highIdeal ℝ B := by
    intro b hb
    have h3 := hcoeff b hb
    rw [hV, hV']
    have h4 : (mapT V - mapT V').coeff b = (mapT V).coeff b - (mapT V').coeff b := by simp
    rw [h4, coeff_mapT, coeff_mapT, h3, sub_self]
  intro a u a' u' hau hau'
  have i1 := sameStat_refl B P.w P.w_pos F.jet G.jet a u a₀ u₀ hau hc
  have i2 := sameStat_refl B P'.w P'.w_pos F'.jet G'.jet a₀' u₀' a' u' hc' hau'
  have := Ideal.add_mem _ (Ideal.add_mem _ i1 hmain) i2
  simpa using this

end ContactRigidity
