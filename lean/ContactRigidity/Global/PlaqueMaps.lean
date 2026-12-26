-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Global.Compare
public import ContactRigidity.Local.AsymClose

/-!
# The flow between plaques

In the parameters of the plaques the time-`T` map of the flow has bounded derivatives, uniformly for
bounded `T`, and its first derivative is at most a constant times `e ^ (-λ T)`, where the constant
does not depend on `T`.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open TauCeti Bundle Metric Set Filter

namespace ContactRigidity

universe u

theorem BddDeriv.sub_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {C C' : ℝ} {f : E → F} {s : Set E} {c : F}
    (h : BddDeriv k C f s) (hc : ‖c‖ ≤ C') : BddDeriv k (C + C') (fun x => f x - c) s := by
  intro x hx
  have hC' : 0 ≤ C' := (norm_nonneg _).trans hc
  refine ⟨(h x hx).1.sub contDiffAt_const, fun i hi => ?_⟩
  rcases i with _ | i
  · rw [norm_iteratedFDeriv_zero]
    have h1 := (h x hx).2 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero] at h1
    exact (norm_sub_le _ _).trans (add_le_add h1 hc)
  · have h1 : fderiv ℝ (fun x => f x - c) = fderiv ℝ f := by
      funext y
      exact fderiv_sub_const c
    rw [← norm_iteratedFDeriv_fderiv, h1, norm_iteratedFDeriv_fderiv]
    exact ((h x hx).2 _ hi).trans (by linarith)

section Joint

variable {n k : ℕ} {M : Type u} [MetricSpace M] [ChartedSpace (Model n) M] {φ : Flow ℝ M}
  {R : (x : M) → TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x} {a : M}
  (D : PlaqueData φ R a k)

theorem PlaqueData.mem_chart {x : M} (hx : x ∈ D.U) : x ∈ (extChartAt (𝓡 n) a).source := by
  have h1 := D.mem_source hx (mem_ball_self one_pos)
  rwa [D.family.centre x hx] at h1

theorem PlaqueData.c_zero {x : M} (hx : x ∈ D.U) : D.c x 0 = extChartAt (𝓡 n) a x := by
  rw [PlaqueData.c, D.family.centre x hx]

theorem PlaqueData.continuousAt_c {x : M} (hx : D.U ∈ 𝓝 x) {s : Model k} (hs : ‖s‖ < 1) :
    ContinuousAt (fun p : M × Model k => D.c p.1 p.2) (x, s) := by
  have h1 := (D.family.continuous_deriv 0).continuousAt (x := (x, s))
    (prod_mem_nhds hx (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hs)))
  have h2 := (continuousMultilinearCurryFin0 ℝ (Model k) (Model n)).continuous.continuousAt
    (x := iteratedFDeriv ℝ 0 (D.c x) s)
  exact ContinuousAt.comp (f := fun p : M × Model k => iteratedFDeriv ℝ 0 (D.c p.1) p.2)
    (x := (x, s)) h2 h1

theorem PlaqueData.continuousAt_e {x : M} (hx : D.U ∈ 𝓝 x) {s : Model k} (hs : ‖s‖ < 1) :
    ContinuousAt (fun p : M × Model k => D.e p.1 p.2) (x, s) := by
  have hx' : x ∈ D.U := mem_of_mem_nhds hx
  have h1 : ContinuousAt (extChartAt (𝓡 n) a).symm (D.c x s) :=
    continuousAt_extChartAt_symm'' ((extChartAt (𝓡 n) a).map_source
      (D.mem_source hx' (mem_ball_zero_iff.2 hs)))
  refine (ContinuousAt.comp (f := fun p : M × Model k => D.c p.1 p.2) (x := (x, s)) h1
    (D.continuousAt_c hx hs)).congr ?_
  filter_upwards [prod_mem_nhds hx (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hs))] with p hp
  exact (D.e_eq hp.1 hp.2).symm

/-- The plaques have locally uniformly bounded derivatives in the chart. -/
theorem PlaqueData.exists_bddDeriv_c {x : M} (hx : D.U ∈ 𝓝 x) (m : ℕ) :
    ∃ ρ > 0, ∃ C, 1 ≤ C ∧ ∀ᶠ y in 𝓝 x, BddDeriv m C (D.c y) (ball 0 ρ) := by
  have h1 : ∀ i ≤ m, ∀ᶠ p : M × Model k in 𝓝 (x, 0),
      ‖iteratedFDeriv ℝ i (D.c p.1) p.2‖ ≤ ‖iteratedFDeriv ℝ i (D.c x) 0‖ + 1 := by
    intro i _
    have h2 := (D.family.continuous_deriv i).continuousAt (x := (x, (0 : Model k)))
      (prod_mem_nhds hx (isOpen_ball.mem_nhds (mem_ball_self one_pos)))
    filter_upwards [h2.norm.eventually_lt_const (lt_add_one _)] with p hp using hp.le
  have h2 : ∀ᶠ p : M × Model k in 𝓝 (x, 0), ∀ i ∈ Finset.range (m + 1),
      ‖iteratedFDeriv ℝ i (D.c p.1) p.2‖ ≤ ‖iteratedFDeriv ℝ i (D.c x) 0‖ + 1 := by
    rw [Filter.eventually_all_finset]
    exact fun i hi => h1 i (by simpa [Nat.lt_succ_iff] using hi)
  have h2' := h2.and ((prod_mem_nhds hx (isOpen_ball.mem_nhds (mem_ball_self (x := (0 : Model k))
    one_pos))))
  rw [nhds_prod_eq] at h2'
  obtain ⟨p₁, hp₁, p₂, hp₂, h3⟩ := Filter.eventually_prod_iff.1 h2'
  obtain ⟨ρ, hρ, h4⟩ := Metric.eventually_nhds_iff_ball.1 hp₂
  have h5 : ∀ i ∈ Finset.range (m + 1), 0 ≤ ‖iteratedFDeriv ℝ i (D.c x) 0‖ + 1 :=
    fun _ _ => by positivity
  refine ⟨ρ, hρ, ∑ i ∈ Finset.range (m + 1), (‖iteratedFDeriv ℝ i (D.c x) 0‖ + 1), ?_, ?_⟩
  · refine le_trans ?_ (Finset.single_le_sum h5 (Finset.mem_range.2 (Nat.succ_pos m)))
    linarith [norm_nonneg (iteratedFDeriv ℝ 0 (D.c x) 0)]
  · filter_upwards [hp₁] with y hy s hs
    obtain ⟨h6, h7, h8⟩ := h3 hy (h4 s hs)
    refine ⟨((D.contDiffOn_c h7).contDiffAt (isOpen_ball.mem_nhds h8)).of_le
      (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤)), fun i hi => ?_⟩
    have h9 : i ∈ Finset.range (m + 1) := Finset.mem_range.2 (by omega)
    exact (h6 i h9).trans (Finset.single_le_sum h5 h9)

theorem AsymClose.shift {φ : Flow ℝ M} {ε : ℝ} {x y : M} (h : AsymClose φ ε x y) {T : ℝ}
    (hT : 0 ≤ T) : AsymClose φ ε (φ T x) (φ T y) := by
  refine ⟨fun t ht => ?_, ?_⟩
  · rw [← φ.map_add, ← φ.map_add]
    exact h.1 _ (by linarith)
  · have h1 : Tendsto (fun t : ℝ => t + T) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_id
    refine (h.2.comp h1).congr fun t => ?_
    rw [Function.comp_apply, φ.map_add, φ.map_add]

end Joint

namespace ContactFlow

variable {d : ℕ} {M : Type u} [MetricSpace M] [ChartedSpace (Model (2 * d + 1)) M]
  [IsManifold (𝓡 (2 * d + 1)) ∞ M] {A : ContactFlow d M} {a b : M}
  (Da : PlaqueData A.flow A.Ps a d) (Db : PlaqueData A.flow A.Ps b d)

/-- The time-`T` map from the plaque of `x` to the plaque of `φ^T x` in the parameters. -/
noncomputable def plaqueMap (T : ℝ) (x : M) (s : Model d) : Model d :=
  Db.Q (extChartAt (𝓡 (2 * d + 1)) b (A.flow T (Da.e x s))) -
    Db.Q (extChartAt (𝓡 (2 * d + 1)) b (A.flow T x))

theorem exists_bddDeriv_plaqueMap {x : M} {T : ℝ} (hx : Da.U ∈ 𝓝 x) (hy : Db.U ∈ 𝓝 (A.flow T x))
    (k : ℕ) : ∃ ρ > 0, ∃ C, ∀ᶠ p : ℝ × M in 𝓝 (T, x),
      BddDeriv k C (plaqueMap Da Db p.1 p.2) (ball 0 ρ) := by
  have hxs := Da.mem_chart (mem_of_mem_nhds hx)
  have hys := Db.mem_chart (mem_of_mem_nhds hy)
  have h1 : ContDiffAt ℝ k (fun p => Db.Q (A.flowChart a b p))
      (T, extChartAt (𝓡 (2 * d + 1)) a x) :=
    Db.Q.contDiff.contDiffAt.comp _ (A.contDiffAt_flowChart hxs hys k)
  obtain ⟨δ, hδ, C₁, hC₁, h2⟩ := exists_bddDeriv_partial h1
  obtain ⟨ρ, hρ, C₂, hC₂, h3⟩ := Da.exists_bddDeriv_c hx k
  have h4 : ∀ᶠ p : M × Model d in 𝓝 (x, 0),
      Da.c p.1 p.2 ∈ ball (extChartAt (𝓡 (2 * d + 1)) a x) δ := by
    have h5 := (Da.continuousAt_c hx (s := 0) (by simp)).tendsto
    rw [Da.c_zero (mem_of_mem_nhds hx)] at h5
    exact h5.eventually (ball_mem_nhds _ hδ)
  rw [nhds_prod_eq] at h4
  obtain ⟨p₁, hp₁, p₂, hp₂, h5⟩ := Filter.eventually_prod_iff.1 h4
  obtain ⟨ρ', hρ', h6⟩ := Metric.eventually_nhds_iff_ball.1 hp₂
  refine ⟨min ρ (min ρ' 1), by positivity, k.factorial * C₁ * C₂ ^ k + C₁, ?_⟩
  have h7 : ∀ᶠ p : ℝ × M in 𝓝 (T, x), p.1 ∈ ball T δ :=
    (continuous_fst.tendsto (T, x)).eventually (ball_mem_nhds T hδ)
  filter_upwards [h7, (continuous_snd.tendsto (T, x)).eventually h3,
    (continuous_snd.tendsto (T, x)).eventually hp₁, (continuous_snd.tendsto (T, x)).eventually hx]
    with p g1 g2 g3 g4
  have g5 : MapsTo (Da.c p.2) (ball 0 (min ρ (min ρ' 1)))
      (ball (extChartAt (𝓡 (2 * d + 1)) a x) δ) := fun s hs =>
    h5 g3 (h6 s (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hs))
  have g6 := BddDeriv.comp isOpen_ball isOpen_ball (h2 p.1 g1)
    (g2.mono le_rfl (ball_subset_ball (min_le_left _ _))) hC₂ (by linarith) g5
  have g7 : ‖Db.Q (extChartAt (𝓡 (2 * d + 1)) b (A.flow p.1 p.2))‖ ≤ C₁ := by
    have g8 := (h2 p.1 g1 _ (g5 (mem_ball_self (by positivity)))).2 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero, Da.c_zero g4] at g8
    simpa only [flowChart, (extChartAt (𝓡 (2 * d + 1)) a).left_inv (Da.mem_chart g4)] using g8
  refine (g6.sub_const g7).congr isOpen_ball fun s hs => ?_
  have hs1 : s ∈ ball (0 : Model d) 1 :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hs
  simp only [Function.comp_apply, plaqueMap, flowChart]
  rw [← Da.e_eq g4 hs1]

/-- The flow carries plaques into plaques, uniformly in the time. -/
theorem exists_plaqueMap_eq {r : ℝ} (hr : 0 < r) : ∃ ρ > 0, ρ ≤ 1 ∧ ∀ x ∈ Da.U, ∀ T, 0 ≤ T →
    A.flow T x ∈ Db.U → ∀ s ∈ ball (0 : Model d) ρ, ‖plaqueMap Da Db T x s‖ < r ∧
      A.flow T (Da.e x s) = Db.e (A.flow T x) (plaqueMap Da Db T x s) := by
  obtain ⟨δ, hδ, h1⟩ := Db.exists_of_asymClose (r := min r 1) (by positivity)
  obtain ⟨ρ, hρ, hρ1, h2⟩ := Da.exists_asymClose hδ
  refine ⟨ρ, hρ, hρ1, fun x hx T hT hy s hs => ?_⟩
  obtain ⟨t, ht, h3⟩ := h1 _ hy _ ((h2 x hx s (mem_ball_zero_iff.1 hs)).shift hT)
  have h4 : plaqueMap Da Db T x s = t := by
    rw [plaqueMap, ← h3,
        Db.family.graph _ hy t (mem_ball_zero_iff.2 (ht.trans_le (min_le_right _ _)))]
    abel
  rw [h4]
  exact ⟨ht.trans_le (min_le_left _ _), h3.symm⟩

/-- A neighbourhood of the centre in which lengths are comparable along the plaques. -/
theorem exists_good_nhds : ∃ W ∈ 𝓝 a, W ⊆ Da.U ∧ ∃ ρ > 0, ρ ≤ 1 ∧ ∃ C, 1 ≤ C ∧ ∀ x ∈ W,
    ∀ s ∈ ball (0 : Model d) ρ, ‖fderiv ℝ (Da.c x) s‖ ≤ C ∧
      ∀ v : TangentSpace (𝓡 (2 * d + 1)) (Da.e x s),
        ‖dch a v‖ ≤ C * A.nrm v ∧ A.nrm v ≤ C * ‖dch a v‖ := by
  obtain ⟨C₁, hC₁, h1⟩ := A.exists_compare a
  obtain ⟨ρ, hρ, C₂, hC₂, h2⟩ := Da.exists_bddDeriv_c Da.U_mem 1
  have h3 : ∀ᶠ p : M × Model d in 𝓝 (a, 0), ∀ v : TangentSpace (𝓡 (2 * d + 1)) (Da.e p.1 p.2),
      ‖dch a v‖ ≤ C₁ * A.nrm v ∧ A.nrm v ≤ C₁ * ‖dch a v‖ := by
    have h4 := (Da.continuousAt_e Da.U_mem (s := 0) (by simp)).tendsto
    rw [Da.family.centre a (mem_of_mem_nhds Da.U_mem)] at h4
    exact h4.eventually h1
  rw [nhds_prod_eq] at h3
  obtain ⟨p₁, hp₁, p₂, hp₂, h5⟩ := Filter.eventually_prod_iff.1 h3
  obtain ⟨ρ', hρ', h6⟩ := Metric.eventually_nhds_iff_ball.1 hp₂
  refine ⟨{x | x ∈ Da.U ∧ p₁ x ∧ BddDeriv 1 C₂ (Da.c x) (ball 0 ρ)},
    Filter.inter_mem Da.U_mem (hp₁.and h2), fun x hx => hx.1, min ρ (min ρ' 1), by positivity,
    (min_le_right _ _).trans (min_le_right _ _), max C₁ C₂, hC₁.trans (le_max_left _ _), ?_⟩
  rintro x ⟨hx1, hx2, hx3⟩ s hs
  refine ⟨?_, fun v => ?_⟩
  · have h7 := (hx3 s (ball_subset_ball (min_le_left _ _) hs)).2 1 le_rfl
    rw [norm_iteratedFDeriv_one] at h7
    exact h7.trans (le_max_right _ _)
  · have h7 := h5 hx2 (h6 s (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hs)) v
    exact ⟨h7.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (A.nrm_nonneg v)),
      h7.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩

/-- **Contraction along the plaques** with a constant that does not depend on the time. -/
theorem norm_fderiv_plaqueMap_le {x : M} {T : ℝ} (hT : 0 ≤ T) (hx : x ∈ Da.U)
    (_hy : A.flow T x ∈ Db.U) {s : Model d} (hs : s ∈ ball (0 : Model d) 1) {Ca Cb : ℝ}
    (hCa : 1 ≤ Ca) (hCb : 1 ≤ Cb) (h1 : ‖fderiv ℝ (Da.c x) s‖ ≤ Ca)
    (h2 : ∀ v : TangentSpace (𝓡 (2 * d + 1)) (Da.e x s), A.nrm v ≤ Ca * ‖dch a v‖)
    (h3 : ∀ v : TangentSpace (𝓡 (2 * d + 1)) (A.flow T (Da.e x s)), ‖dch b v‖ ≤ Cb * A.nrm v)
    (h4 : A.flow T (Da.e x s) ∈ (extChartAt (𝓡 (2 * d + 1)) b).source) :
    ‖fderiv ℝ (plaqueMap Da Db T x) s‖ ≤
      ‖Db.Q‖ * (Cb * (A.split.C * (Ca * Ca))) * Real.exp (-(A.split.rate * T)) := by
  have he : MDifferentiableAt (𝓡 d) (𝓡 (2 * d + 1)) (Da.e x) s :=
    ((Da.contMDiffOn_e hx).contMDiffAt (isOpen_ball.mem_nhds hs)).mdifferentiableAt (by simp)
  have hφ : MDifferentiableAt (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) (A.flow T) (Da.e x s) :=
    (A.smooth.contMDiff_apply T).mdifferentiable (by simp) _
  have hχb : MDifferentiableAt (𝓡 (2 * d + 1)) 𝓘(ℝ, Model (2 * d + 1))
      (extChartAt (𝓡 (2 * d + 1)) b) (A.flow T (Da.e x s)) :=
    mdifferentiableAt_extChartAt (by simpa using h4)
  have hχa : MDifferentiableAt (𝓡 (2 * d + 1)) 𝓘(ℝ, Model (2 * d + 1))
      (extChartAt (𝓡 (2 * d + 1)) a) (Da.e x s) :=
    mdifferentiableAt_extChartAt (Da.family.mem_source x hx s hs)
  -- the derivative as a composition
  have e1 := hasFDerivAt_comp_curve (f := fun z => extChartAt (𝓡 (2 * d + 1)) b (A.flow T z))
    (hχb.comp _ hφ) he
  have e2 : HasFDerivAt (plaqueMap Da Db T x) _ s :=
    (Db.Q.hasFDerivAt.comp s e1).sub_const (Db.Q (extChartAt (𝓡 (2 * d + 1)) b (A.flow T x)))
  rw [e2.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by
    have := A.split.C_pos.le
    positivity) fun v => ?_
  set w := mfderiv (𝓡 d) (𝓡 (2 * d + 1)) (Da.e x) s v with hw
  have e3 : mvfderiv (𝓡 (2 * d + 1)) (fun z => extChartAt (𝓡 (2 * d + 1)) b (A.flow T z))
      (Da.e x s) w = dch b (mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) (A.flow T) (Da.e x s) w) :=
    DFunLike.congr_fun (hχb.hasMFDerivAt.comp _ hφ.hasMFDerivAt).mfderiv w
  have e4 : dch a w = fderiv ℝ (Da.c x) s v :=
    (DFunLike.congr_fun (hasFDerivAt_comp_curve hχa he).fderiv v).symm
  have e5 : A.Ps (Da.e x s) w = w := by
    obtain ⟨w', hw'⟩ : w ∈ range (A.Ps (Da.e x s)) := by
      rw [← Da.tangent x hx s hs]
      exact mem_range_self v
    rw [← hw', A.Ps_idem]
  have e6 : ‖dch a w‖ ≤ Ca * ‖v‖ := by
    rw [e4]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  have e7 : A.nrm (mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) (A.flow T) (Da.e x s) w) ≤
      A.split.C * Real.exp (-(A.split.rate * T)) * A.nrm w := by
    have e8 := A.nrm_contract_s hT (Da.e x s) w
    rwa [e5] at e8
  change ‖Db.Q (mvfderiv (𝓡 (2 * d + 1)) (fun z => extChartAt (𝓡 (2 * d + 1)) b (A.flow T z))
    (Da.e x s) w)‖ ≤ _
  have hC := A.split.C_pos.le
  have hexp := (Real.exp_pos (-(A.split.rate * T))).le
  rw [e3]
  calc _ ≤ ‖Db.Q‖ * ‖dch b (mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) (A.flow T) (Da.e x s) w)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖Db.Q‖ * (Cb * (A.split.C * Real.exp (-(A.split.rate * T)) * (Ca * (Ca * ‖v‖)))) := by
        refine mul_le_mul_of_nonneg_left ((h3 _).trans (mul_le_mul_of_nonneg_left (e7.trans
          (mul_le_mul_of_nonneg_left ((h2 w).trans (mul_le_mul_of_nonneg_left e6 (by linarith)))
            (by positivity))) (by linarith))) (norm_nonneg _)
    _ = _ := by ring

end ContactFlow

end ContactRigidity
