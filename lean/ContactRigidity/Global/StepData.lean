-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Global.PlaqueMaps

/-!
# One turn of the flow in charts, with uniform constants

For finitely many charts and compact sets in them: the time-`T` map between the plaques, the
backward flow on the target side, and the relation that a conjugacy satisfies. -/

@[expose] public section

open scoped Manifold ContDiff Topology
open TauCeti Bundle Metric Set Filter

namespace ContactRigidity

universe u

theorem BddDeriv.comp_add_left {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {C : ℝ} {f : E → F} {s t : Set E} {a : E}
    (h : BddDeriv k C f s) (hst : ∀ x ∈ t, a + x ∈ s) : BddDeriv k C (fun x => f (a + x)) t := by
  intro x hx
  refine ⟨(h _ (hst x hx)).1.comp x (contDiff_const.add contDiff_id).contDiffAt, fun i hi => ?_⟩
  rw [iteratedFDeriv_comp_add_left]
  exact (h _ (hst x hx)).2 i hi

namespace ContactFlow

section Target

variable {d : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model (2 * d + 1)) M]
  [IsManifold (𝓡 (2 * d + 1)) ∞ M] (A : ContactFlow d M)

theorem reverse_nrm {x : M} (v : TangentSpace (𝓡 (2 * d + 1)) x) : A.reverse.nrm v = A.nrm v := by
  have key : ∀ (Y : (x : M) → TangentSpace (𝓡 (2 * d + 1)) x)
      (hY : Y = fun x => -A.form.reebVectorField x)
      (S : HyperbolicSplitting Y A.flow.reverse), S ≍ A.split.reverse →
        S.metric = A.split.metric := by
    rintro _ rfl S hS
    rw [eq_of_heq hS]
    rfl
  have h1 : A.reverse.split.metric = A.split.metric :=
    key _ (reebVectorField_neg_eq A.isContact) _ (by simp [reverse])
  rw [nrm, nrm, h1]

/-- The derivative of the flow in charts is bounded by the growth of lengths. -/
theorem norm_fderiv_flowChart_le {a b z : M} {t G C : ℝ} (hC : 1 ≤ C) (hG : 0 ≤ G)
    (hz : z ∈ (extChartAt (𝓡 (2 * d + 1)) a).source)
    (hy : A.flow t z ∈ (extChartAt (𝓡 (2 * d + 1)) b).source)
    (h1 : ∀ v : TangentSpace (𝓡 (2 * d + 1)) z, A.nrm v ≤ C * ‖dch a v‖)
    (h2 : ∀ v : TangentSpace (𝓡 (2 * d + 1)) (A.flow t z), ‖dch b v‖ ≤ C * A.nrm v)
    (h3 : ∀ v : TangentSpace (𝓡 (2 * d + 1)) z,
      A.nrm (mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) (A.flow t) z v) ≤ G * A.nrm v) :
    ‖fderiv ℝ (fun m => A.flowChart a b (t, m)) (extChartAt (𝓡 (2 * d + 1)) a z)‖ ≤
      C * C * G := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  obtain ⟨v, rfl⟩ : ∃ v : TangentSpace (𝓡 (2 * d + 1)) z, dch a v = w := by
    refine ⟨mfderivWithin 𝓘(ℝ, Model (2 * d + 1)) (𝓡 (2 * d + 1))
        (extChartAt (𝓡 (2 * d + 1)) a).symm
      (range (𝓡 (2 * d + 1))) (extChartAt (𝓡 (2 * d + 1)) a z) w, ?_⟩
    exact DFunLike.congr_fun (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' hz) w
  rw [A.fderiv_flowChart hz hy v]
  calc _ ≤ C * (G * (C * ‖dch a v‖)) := (h2 _).trans (mul_le_mul_of_nonneg_left ((h3 v).trans
        (mul_le_mul_of_nonneg_left (h1 v) hG)) (by linarith))
    _ = _ := by ring

end Target

section Step

variable {d : ℕ} {M M' : Type u} [MetricSpace M] [ChartedSpace (Model (2 * d + 1)) M]
  [IsManifold (𝓡 (2 * d + 1)) ∞ M] [MetricSpace M'] [ChartedSpace (Model (2 * d + 1)) M']
  [IsManifold (𝓡 (2 * d + 1)) ∞ M'] {A : ContactFlow d M} (B : ContactFlow d M') (h : M → M')

/-- The map `h` on a plaque, in the chart of the target, with value `0` at the centre. -/
noncomputable def leafMap {a : M} (Da : PlaqueData A.flow A.Ps a d) (x : M) (s : Model d) :
    Model (2 * d + 1) :=
  extChartAt (𝓡 (2 * d + 1)) (h a) (h (Da.e x s)) - extChartAt (𝓡 (2 * d + 1)) (h a) (h x)

/-- The backward flow on the target side from the chart at `h b`, centred at `h y`, to the chart at
`h a`, centred at `h x`. -/
noncomputable def backMap (a b x y : M) (T : ℝ) (m : Model (2 * d + 1)) : Model (2 * d + 1) :=
  B.flowChart (h b) (h a) (-T, extChartAt (𝓡 (2 * d + 1)) (h b) (h y) + m) -
    extChartAt (𝓡 (2 * d + 1)) (h a) (h x)

/-- An open set of centres near `a` with uniform comparison of lengths on both sides. -/
structure GoodSet {a : M} (Da : PlaqueData A.flow A.Ps a d) (W : Set M) (W' : Set M') (ρ C : ℝ) :
    Prop where
  isOpen : IsOpen W
  sub : W ⊆ Da.U
  ρ_pos : 0 < ρ
  ρ_le : ρ ≤ 1
  one_le : 1 ≤ C
  plaque : ∀ x ∈ W, ∀ s ∈ ball (0 : Model d) ρ, ‖fderiv ℝ (Da.c x) s‖ ≤ C ∧
    ∀ v : TangentSpace (𝓡 (2 * d + 1)) (Da.e x s),
      ‖dch a v‖ ≤ C * A.nrm v ∧ A.nrm v ≤ C * ‖dch a v‖
  isOpen' : IsOpen W'
  maps : ∀ x ∈ W, h x ∈ W'
  sub' : W' ⊆ (extChartAt (𝓡 (2 * d + 1)) (h a)).source
  target : ∀ z ∈ W', ∀ v : TangentSpace (𝓡 (2 * d + 1)) z,
    ‖dch (h a) v‖ ≤ C * B.nrm v ∧ B.nrm v ≤ C * ‖dch (h a) v‖

variable {h}

theorem exists_goodSet (hh : Continuous h) {a : M} (Da : PlaqueData A.flow A.Ps a d) :
    ∃ W ∈ 𝓝 a, ∃ W' ρ C, GoodSet B h Da W W' ρ C := by
  obtain ⟨V, hV, hVU, ρ, hρ, hρ1, C, hC, h1⟩ := exists_good_nhds Da
  obtain ⟨C', hC', h2⟩ := B.exists_compare (h a)
  obtain ⟨W', hW'sub, hW', haW'⟩ := _root_.mem_nhds_iff.1 (h2.and
    ((isOpen_extChartAt_source (I := 𝓡 (2 * d + 1)) (h a)).mem_nhds (mem_extChartAt_source (h a))))
  obtain ⟨W, hWsub, hW, haW⟩ := _root_.mem_nhds_iff.1
    (Filter.inter_mem hV (hh.continuousAt.preimage_mem_nhds (hW'.mem_nhds haW')))
  refine ⟨W, hW.mem_nhds haW, W', ρ, max C C', hW, fun x hx => hVU (hWsub hx).1, hρ, hρ1,
    hC.trans (le_max_left _ _), fun x hx s hs => ?_, hW', fun x hx => (hWsub hx).2,
    fun z hz => (hW'sub hz).2, fun z hz v => ?_⟩
  · obtain ⟨h3, h4⟩ := h1 x (hWsub hx).1 s hs
    exact ⟨h3.trans (le_max_left _ _), fun v =>
      ⟨(h4 v).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (A.nrm_nonneg v)),
        (h4 v).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩⟩
  · obtain ⟨h3, h4⟩ := (hW'sub hz).1 v
    exact ⟨h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (B.nrm_nonneg v)),
      h4.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

/-- The relation between the maps on two plaques. -/
theorem leafMap_eq (hconj : ∀ t x, h (A.flow t x) = B.flow t (h x)) {a b : M}
    (Da : PlaqueData A.flow A.Ps a d) (Db : PlaqueData A.flow A.Ps b d) {x : M} {T : ℝ}
    {s : Model d} (h1 : A.flow T (Da.e x s) = Db.e (A.flow T x) (plaqueMap Da Db T x s))
    (h2 : h (Db.e (A.flow T x) (plaqueMap Da Db T x s)) ∈
      (extChartAt (𝓡 (2 * d + 1)) (h b)).source) :
    leafMap h Da x s = backMap B h a b x (A.flow T x) T
      (leafMap h Db (A.flow T x) (plaqueMap Da Db T x s)) := by
  rw [leafMap, backMap, leafMap, add_sub_cancel, flowChart]
  simp only
  rw [(extChartAt (𝓡 (2 * d + 1)) (h b)).left_inv h2, ← h1, hconj, ← B.flow.map_add]
  simp

/-- The local statement for the backward flow. -/
theorem exists_bddDeriv_backMap (hh : Continuous h)
    (hconj : ∀ t x, h (A.flow t x) = B.flow t (h x)) {a b x : M} {T : ℝ} {Wa Wb : Set M'}
    (hWa : IsOpen Wa) (hWb : IsOpen Wb) (hWas : Wa ⊆ (extChartAt (𝓡 (2 * d + 1)) (h a)).source)
    (hWbs : Wb ⊆ (extChartAt (𝓡 (2 * d + 1)) (h b)).source) (hx : h x ∈ Wa)
    (hy : h (A.flow T x) ∈ Wb) (k : ℕ) :
    ∃ ρ > 0, ∃ C, ∀ᶠ p : ℝ × M in 𝓝 (T, x),
      BddDeriv k C (backMap B h a b p.2 (A.flow p.1 p.2) p.1) (ball 0 ρ) ∧
      ∀ m ∈ ball (0 : Model (2 * d + 1)) ρ, ∃ z ∈ Wb, B.flow (-p.1) z ∈ Wa ∧
        extChartAt (𝓡 (2 * d + 1)) (h b) z =
          extChartAt (𝓡 (2 * d + 1)) (h b) (h (A.flow p.1 p.2)) + m := by
  have hback : ∀ (T : ℝ) (x : M), B.flow (-T) (h (A.flow T x)) = h x := fun T x => by
    rw [hconj, ← B.flow.map_add]; simp
  have hy' : B.flow (-T) (h (A.flow T x)) ∈ (extChartAt (𝓡 (2 * d + 1)) (h a)).source := by
    rw [hback]; exact hWas hx
  obtain ⟨δ, hδ, C, hC, h1⟩ := exists_bddDeriv_partial (B.contDiffAt_flowChart (hWbs hy) hy' k)
  set m₁ := extChartAt (𝓡 (2 * d + 1)) (h b) (h (A.flow T x)) with hm₁
  -- the coordinates of the centre
  have hcen : Tendsto (fun p : ℝ × M => extChartAt (𝓡 (2 * d + 1)) (h b) (h (A.flow p.1 p.2)))
      (𝓝 (T, x)) (𝓝 m₁) := by
    have h2 : Tendsto (fun p : ℝ × M => h (A.flow p.1 p.2)) (𝓝 (T, x)) (𝓝 (h (A.flow T x))) :=
      (hh.comp (A.flow.continuous continuous_fst continuous_snd)).tendsto (T, x)
    exact (continuousAt_extChartAt' (hWbs hy)).tendsto.comp h2
  -- points near the centre
  have hz : ∀ᶠ q : ℝ × Model (2 * d + 1) in 𝓝 (T, m₁),
      q.2 ∈ (extChartAt (𝓡 (2 * d + 1)) (h b)).target ∧
      (extChartAt (𝓡 (2 * d + 1)) (h b)).symm q.2 ∈ Wb ∧
      B.flow (-q.1) ((extChartAt (𝓡 (2 * d + 1)) (h b)).symm q.2) ∈ Wa := by
    have hmt : m₁ ∈ (extChartAt (𝓡 (2 * d + 1)) (h b)).target :=
      (extChartAt (𝓡 (2 * d + 1)) (h b)).map_source (hWbs hy)
    have hinv : (extChartAt (𝓡 (2 * d + 1)) (h b)).symm m₁ = h (A.flow T x) :=
      (extChartAt (𝓡 (2 * d + 1)) (h b)).left_inv (hWbs hy)
    have h2 : Tendsto (fun q : ℝ × Model (2 * d + 1) =>
        (extChartAt (𝓡 (2 * d + 1)) (h b)).symm q.2) (𝓝 (T, m₁)) (𝓝 (h (A.flow T x))) := by
      have h3 := (continuousAt_extChartAt_symm'' (I := 𝓡 (2 * d + 1)) hmt).tendsto
      rw [hinv] at h3
      exact h3.comp (continuous_snd.tendsto (T, m₁))
    have h3 : Tendsto (fun q : ℝ × Model (2 * d + 1) => B.flow (-q.1)
        ((extChartAt (𝓡 (2 * d + 1)) (h b)).symm q.2)) (𝓝 (T, m₁)) (𝓝 (h x)) := by
      have h4 : Tendsto (fun q : ℝ × M' => B.flow q.1 q.2) (𝓝 (-T, h (A.flow T x)))
          (𝓝 (B.flow (-T) (h (A.flow T x)))) :=
        (B.flow.continuous continuous_fst continuous_snd).tendsto (-T, h (A.flow T x))
      rw [hback] at h4
      exact h4.comp (((continuous_neg.comp continuous_fst).tendsto (T, m₁)).prodMk_nhds h2)
    exact ((continuous_snd.tendsto (T, m₁)).eventually
      ((isOpen_extChartAt_target (h b)).mem_nhds hmt)).and
        ((h2.eventually (hWb.mem_nhds hy)).and (h3.eventually (hWa.mem_nhds hx)))
  obtain ⟨δ', hδ', h2⟩ := Metric.eventually_nhds_iff_ball.1 hz
  refine ⟨min (δ / 2) (δ' / 2), by positivity, C + C, ?_⟩
  have h3 : ∀ᶠ p : ℝ × M in 𝓝 (T, x), p.1 ∈ ball T (min δ δ') :=
    (continuous_fst.tendsto (T, x)).eventually (ball_mem_nhds T (by positivity))
  filter_upwards
      [h3, hcen.eventually (ball_mem_nhds m₁ (show 0 < min (δ / 2) (δ' / 2) by positivity)),
    ((hh.comp (A.flow.continuous continuous_fst continuous_snd)).tendsto (T, x)).eventually
      (hWb.mem_nhds hy)] with p g1 g2 g3
  rw [mem_ball] at g1
  replace g3 : h (A.flow p.1 p.2) ∈ Wb := g3
  have g4 : ∀ m ∈ ball (0 : Model (2 * d + 1)) (min (δ / 2) (δ' / 2)),
      dist (extChartAt (𝓡 (2 * d + 1)) (h b) (h (A.flow p.1 p.2)) + m) m₁ < min δ δ' := by
    intro m hm
    rw [mem_ball_zero_iff] at hm
    have g5 := g2
    rw [dist_eq_norm] at g5 ⊢
    have g6 : extChartAt (𝓡 (2 * d + 1)) (h b) (h (A.flow p.1 p.2)) + m - m₁ =
      (extChartAt (𝓡 (2 * d + 1)) (h b) (h (A.flow p.1 p.2)) - m₁) + m := by abel
    rw [g6]
    refine (norm_add_le _ _).trans_lt (lt_min ?_ ?_)
    · linarith [min_le_left (δ / 2) (δ' / 2)]
    · linarith [min_le_right (δ / 2) (δ' / 2)]
  refine ⟨?_, fun m hm => ?_⟩
  · have g5 : -p.1 ∈ ball (-T) δ := by
      rw [mem_ball, dist_neg_neg]
      exact g1.trans_le (min_le_left _ _)
    have g6 := (h1 (-p.1) g5).comp_add_left (t := ball 0 (min (δ / 2) (δ' / 2)))
      (a := extChartAt (𝓡 (2 * d + 1)) (h b) (h (A.flow p.1 p.2)))
      fun m hm => (g4 m hm).trans_le (min_le_left _ _)
    refine g6.sub_const ?_
    have g7 := (g6 0 (mem_ball_self (by positivity))).2 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero, add_zero, flowChart] at g7
    simp only at g7
    rwa [(extChartAt (𝓡 (2 * d + 1)) (h b)).left_inv (hWbs g3), hback] at g7
  · have g5 : (p.1, extChartAt (𝓡 (2 * d + 1)) (h b) (h (A.flow p.1 p.2)) + m) ∈
        ball (T, m₁) δ' := by
      rw [mem_ball, Prod.dist_eq]
      exact max_lt (g1.trans_le (min_le_right _ _)) ((g4 m hm).trans_le (min_le_right _ _))
    obtain ⟨g6, g7, g8⟩ := h2 _ g5
    exact ⟨_, g7, g8, (extChartAt (𝓡 (2 * d + 1)) (h b)).right_inv g6⟩

end Step

end ContactFlow

end ContactRigidity
