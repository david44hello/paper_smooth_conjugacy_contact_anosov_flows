-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Global.StepData
public import ContactRigidity.Global.PeriodicSmooth

/-!
# Bounds on the plaques of periodic points that do not depend on the point

The maps on the plaques along a periodic orbit form a finite cycle, to which the theorem on uniform
bounds along cycles applies. All constants depend only on finitely many charts.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open TauCeti Bundle Metric Set Filter

namespace ContactRigidity

universe u

theorem BddDeriv.scale {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {C c₁ c₂ : ℝ} {f : E → F} {s t : Set E}
    (hc₂ : 0 ≤ c₂) (h : BddDeriv k C f s) (hst : ∀ x ∈ t, c₂ • x ∈ s) :
    ∀ x ∈ t, ContDiffAt ℝ k (fun x => c₁ • f (c₂ • x)) x ∧ ∀ i ≤ k,
      ‖iteratedFDeriv ℝ i (fun x => c₁ • f (c₂ • x)) x‖ ≤ |c₁| * c₂ ^ i * C := by
  intro x hx
  have h1 := h _ (hst x hx)
  refine ⟨contDiffAt_const.smul (h1.1.comp x (contDiff_const.smul contDiff_id).contDiffAt),
    fun i hi => ?_⟩
  refine (norm_iteratedFDeriv_scale_le hc₂ (h1.1.of_le (by exact_mod_cast hi))).trans ?_
  exact mul_le_mul_of_nonneg_left (h1.2 i hi) (by positivity)

namespace ContactFlow

variable {d : ℕ} {M M' : Type u} [MetricSpace M] [CompactSpace M]
  [ChartedSpace (Model (2 * d + 1)) M] [IsManifold (𝓡 (2 * d + 1)) ∞ M]
  [MetricSpace M'] [CompactSpace M'] [ChartedSpace (Model (2 * d + 1)) M']
  [IsManifold (𝓡 (2 * d + 1)) ∞ M'] {A : ContactFlow d M} (B : ContactFlow d M') {h : M → M'}

omit [CompactSpace M] [CompactSpace M'] in
theorem leafMap_zero {a : M} (Da : PlaqueData A.flow A.Ps a d) {x : M} (hx : x ∈ Da.U) :
    leafMap h Da x 0 = 0 := by
  rw [leafMap, Da.family.centre x hx, sub_self]

/-- Small discs are mapped to small sets, uniformly on compact sets of centres. -/
theorem exists_leafMap_small (hh : Continuous h) {a : M} (Da : PlaqueData A.flow A.Ps a d)
    {L W : Set M} (hL : IsCompact L) (hW : IsOpen W) (hLW : L ⊆ W) (hWU : W ⊆ Da.U)
    (hWs : ∀ x ∈ W, h x ∈ (extChartAt (𝓡 (2 * d + 1)) (h a)).source) {ν : ℝ} (hν : 0 < ν) :
    ∃ ρ > 0, ρ ≤ 1 ∧ ∀ x ∈ L, ∀ s ∈ ball (0 : Model d) ρ, ‖leafMap h Da x s‖ ≤ ν ∧
      h (Da.e x s) ∈ (extChartAt (𝓡 (2 * d + 1)) (h a)).source := by
  obtain ⟨ρ, hρ, -, -, h1⟩ := exists_uniform_const hL
    (P := fun x ρ _ => ∀ s ∈ ball (0 : Model d) ρ, ‖leafMap h Da x s‖ ≤ ν ∧
      h (Da.e x s) ∈ (extChartAt (𝓡 (2 * d + 1)) (h a)).source)
    (fun x ρ ρ' _ _ hρ _ h s hs => h s (ball_subset_ball hρ hs)) (by
      intro x hx
      have hxW := hLW hx
      have hU : Da.U ∈ 𝓝 x := mem_of_superset (hW.mem_nhds hxW) hWU
      have h2 : Tendsto (fun p : M × Model d => h (Da.e p.1 p.2)) (𝓝 (x, 0)) (𝓝 (h x)) := by
        have h3 := (Da.continuousAt_e hU (s := 0) (by simp)).tendsto
        rw [Da.family.centre x (hWU hxW)] at h3
        exact (hh.tendsto x).comp h3
      have h3 : Tendsto (fun p : M × Model d => ‖leafMap h Da p.1 p.2‖) (𝓝 (x, 0)) (𝓝 0) := by
        have h4 := (continuousAt_extChartAt' (I := 𝓡 (2 * d + 1)) (hWs x hxW)).tendsto
        have h5 : Tendsto (fun p : M × Model d => h p.1) (𝓝 (x, 0)) (𝓝 (h x)) :=
          (hh.tendsto x).comp (continuous_fst.tendsto (x, (0 : Model d)))
        have h6 := ((h4.comp h2).sub (h4.comp h5)).norm
        rwa [sub_self, norm_zero] at h6
      have h4 := (h3.eventually_lt_const hν).and
        (h2.eventually ((isOpen_extChartAt_source (h a)).mem_nhds (hWs x hxW)))
      rw [nhds_prod_eq] at h4
      obtain ⟨p₁, hp₁, p₂, hp₂, h5⟩ := Filter.eventually_prod_iff.1 h4
      obtain ⟨ρ, hρ, h6⟩ := Metric.eventually_nhds_iff_ball.1 hp₂
      refine ⟨ρ, hρ, 0, Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_⟩
      filter_upwards [hp₁] with y hy s hs
      obtain ⟨h7, h8⟩ := h5 hy (h6 s hs)
      exact ⟨h7.le, h8⟩)
  exact ⟨min ρ 1, by positivity, min_le_right _ _, fun x hx s hs =>
    h1 x hx s (ball_subset_ball (min_le_left _ _) hs)⟩

set_option maxHeartbeats 1600000 in
-- one long proof with many constants that depend on each other
/-- **Uniform bounds on the plaques of periodic points.** -/
theorem exists_periodic_bound (hh : Continuous h) (hconj : ∀ t x, h (A.flow t x) = B.flow t (h x))
    (D : ∀ p : M, PlaqueData A.flow A.Ps p d)
    (hper : ∀ p, ∀ x ∈ (D p).U, ∀ T, 0 < T → A.flow T x = x → ∀ m : ℕ,
      ContMDiffAt (𝓡 d) (𝓡 (2 * d + 1)) m (fun s => h ((D p).e x s)) 0) (p : M) :
    ∃ V ∈ 𝓝 p, V ⊆ (D p).U ∧ (∀ x ∈ V, h x ∈ (extChartAt (𝓡 (2 * d + 1)) (h p)).source) ∧
      ∀ m : ℕ, ∃ ρ > 0, ∃ C, ∀ x ∈ V, (∃ T, 0 < T ∧ A.flow T x = x) →
        BddDeriv m C (leafMap h (D p) x) (ball 0 ρ) := by
  choose W hW W' ρg Cg hgood using fun p => exists_goodSet B hh (D p)
  choose K hKn hKW hK using fun p => local_compact_nhds (hW p)
  refine ⟨K p, hKn p, (hKW p).trans (hgood p).sub,
    fun x hx => (hgood p).sub' ((hgood p).maps x (hKW p hx)), fun m => ?_⟩
  -- finitely many charts
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover K hKn
  classical
  let κ : Type u := {q // q ∈ insert p t}
  have : Finite κ := inferInstance
  let i₀ : κ := ⟨p, Finset.mem_insert_self _ _⟩
  have hcov : ∀ x : M, ∃ i : κ, x ∈ K i.1 := fun x => by
    have h1 : x ∈ ⋃ q ∈ t, K q := by rw [ht]; trivial
    obtain ⟨q, hq, h2⟩ := mem_iUnion₂.1 h1
    exact ⟨⟨q, Finset.mem_insert_of_mem hq⟩, h2⟩
  -- the constants of the comparison of lengths
  obtain ⟨ρ₁, hρ₁, C₁, hC₁, g1⟩ := exists_uniform_const_finite (ι := κ)
    (P := fun i ρ C => ρ ≤ ρg i.1 ∧ Cg i.1 ≤ C ∧ ‖(D i.1).Q‖ ≤ C)
    (fun i ρ ρ' C C' hρ hC h => ⟨hρ.trans h.1, h.2.1.trans hC, h.2.2.trans hC⟩)
    (fun i => ⟨ρg i.1, (hgood i.1).ρ_pos, max (Cg i.1) ‖(D i.1).Q‖, le_rfl, le_max_left _ _,
      le_max_right _ _⟩)
  obtain ⟨G, Lam, hG, hLam, hgrow⟩ := B.reverse.exists_growth
  set lam := A.split.rate with hlam
  have hlam0 : 0 < lam := A.split.rate_pos
  have hCs := A.split.C_pos
  -- the order
  obtain ⟨k₁, hk₁⟩ := exists_nat_gt (Lam / lam)
  set k := max (max k₁ m) 1 with hk
  have hk1 : 1 ≤ k := le_max_right _ _
  have hmk : m ≤ k := (le_max_right _ _).trans (le_max_left _ _)
  have hgap : Lam < k * lam := by
    rw [div_lt_iff₀ hlam0] at hk₁
    refine hk₁.trans_le (mul_le_mul_of_nonneg_right ?_ hlam0.le)
    exact_mod_cast (le_max_left _ _).trans (le_max_left _ _)
  set C₀ := max (C₁ * (C₁ * (A.split.C * (C₁ * C₁)))) (C₁ * C₁ * G) with hC₀
  have hC₀1 : 1 ≤ C₀ := by
    refine le_trans ?_ (le_max_right _ _)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC₁ hC₁) hG
  obtain ⟨T₀, hT₀, hcycle⟩ :=
      exists_time_uniform_bound (Model d) (Model (2 * d + 1)) k hk1 lam Lam C₀
    hlam0 hC₀1 hgap
  -- the time
  obtain ⟨T₁, hT₁⟩ : ∃ T₁ : ℝ, ∀ T, T₁ ≤ T → C₀ * Real.exp (-(lam * T)) < 1 / 2 := by
    have h1 : Tendsto (fun T : ℝ => C₀ * Real.exp (-(lam * T))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun T : ℝ => -(lam * T)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hlam0)
      simpa using (Real.tendsto_exp_atBot.comp h2).const_mul C₀
    exact eventually_atTop.1 (h1.eventually_lt_const (by norm_num))
  set Tm := max T₀ T₁ with hTm
  have hTm0 : 0 < Tm := hT₀.trans_le (le_max_left _ _)
  -- uniform bounds for one turn
  have hpair : ∀ q : κ × κ, ∃ ρ > 0, ∃ C, ∀ T ∈ Icc Tm (2 * Tm), ∀ x ∈ K q.1.1,
      A.flow T x ∈ K q.2.1 →
      BddDeriv k C (plaqueMap (D q.1.1) (D q.2.1) T x) (ball 0 ρ) ∧
      BddDeriv k C (backMap B h q.1.1 q.2.1 x (A.flow T x) T) (ball 0 ρ) ∧
      ∀ m ∈ ball (0 : Model (2 * d + 1)) ρ, ∃ z ∈ W' q.2.1, B.flow (-T) z ∈ W' q.1.1 ∧
        extChartAt (𝓡 (2 * d + 1)) (h q.2.1) z =
          extChartAt (𝓡 (2 * d + 1)) (h q.2.1) (h (A.flow T x)) + m := by
    rintro ⟨i, j⟩
    have hcpt : IsCompact ((Icc Tm (2 * Tm) ×ˢ K i.1) ∩
        (fun q : ℝ × M => A.flow q.1 q.2) ⁻¹' K j.1) :=
      (isCompact_Icc.prod (hK i.1)).inter_right
        ((hK j.1).isClosed.preimage (A.flow.continuous continuous_fst continuous_snd))
    obtain ⟨ρ, hρ, C, -, h1⟩ := exists_uniform_const hcpt
      (P := fun q ρ C => BddDeriv k C (plaqueMap (D i.1) (D j.1) q.1 q.2) (ball 0 ρ) ∧
        BddDeriv k C (backMap B h i.1 j.1 q.2 (A.flow q.1 q.2) q.1) (ball 0 ρ) ∧
        ∀ m ∈ ball (0 : Model (2 * d + 1)) ρ, ∃ z ∈ W' j.1, B.flow (-q.1) z ∈ W' i.1 ∧
          extChartAt (𝓡 (2 * d + 1)) (h j.1) z =
            extChartAt (𝓡 (2 * d + 1)) (h j.1) (h (A.flow q.1 q.2)) + m)
      (fun q ρ ρ' C C' hρ hC h => ⟨h.1.mono hC (ball_subset_ball hρ),
        h.2.1.mono hC (ball_subset_ball hρ), fun m hm => h.2.2 m (ball_subset_ball hρ hm)⟩) (by
        rintro ⟨T, x⟩ ⟨⟨hT, hx⟩, hy⟩
        have hxW : x ∈ W i.1 := hKW i.1 hx
        have hyW : A.flow T x ∈ W j.1 := hKW j.1 hy
        obtain ⟨ρ, hρ, C, h2⟩ := exists_bddDeriv_plaqueMap (D i.1) (D j.1)
          (mem_of_superset ((hgood i.1).isOpen.mem_nhds hxW) (hgood i.1).sub)
          (mem_of_superset ((hgood j.1).isOpen.mem_nhds hyW) (hgood j.1).sub) k
        obtain ⟨ρ', hρ', C', h3⟩ := exists_bddDeriv_backMap B hh hconj (hgood i.1).isOpen'
          (hgood j.1).isOpen' (hgood i.1).sub' (hgood j.1).sub' ((hgood i.1).maps x hxW)
          ((hgood j.1).maps _ hyW) k
        refine ⟨min ρ ρ', by positivity, max C C',
            Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_⟩
        filter_upwards [h2, h3] with q g2 g3
        exact ⟨g2.mono (le_max_left _ _) (ball_subset_ball (min_le_left _ _)),
          g3.1.mono (le_max_right _ _) (ball_subset_ball (min_le_right _ _)),
          fun m hm => g3.2 m (ball_subset_ball (min_le_right _ _) hm)⟩)
    exact ⟨ρ, hρ, C, fun T hT x hx hy => h1 (T, x) ⟨⟨hT, hx⟩, hy⟩⟩
  obtain ⟨ρ₂, hρ₂, C₂, hC₂, g2⟩ := exists_uniform_const_finite (ι := κ × κ)
    (P := fun q ρ C => ∀ T ∈ Icc Tm (2 * Tm), ∀ x ∈ K q.1.1, A.flow T x ∈ K q.2.1 →
      BddDeriv k C (plaqueMap (D q.1.1) (D q.2.1) T x) (ball 0 ρ) ∧
      BddDeriv k C (backMap B h q.1.1 q.2.1 x (A.flow T x) T) (ball 0 ρ) ∧
      ∀ m ∈ ball (0 : Model (2 * d + 1)) ρ, ∃ z ∈ W' q.2.1, B.flow (-T) z ∈ W' q.1.1 ∧
        extChartAt (𝓡 (2 * d + 1)) (h q.2.1) z =
          extChartAt (𝓡 (2 * d + 1)) (h q.2.1) (h (A.flow T x)) + m)
    (fun q ρ ρ' C C' hρ hC h T hT x hx hy => ⟨(h T hT x hx hy).1.mono hC (ball_subset_ball hρ),
      (h T hT x hx hy).2.1.mono hC (ball_subset_ball hρ),
      fun m hm => (h T hT x hx hy).2.2 m (ball_subset_ball hρ hm)⟩) hpair
  -- the scale of the target
  set ν := min (ρ₂ / 2) (1 / C₂) with hν
  have hC₂0 : 0 < C₂ := by linarith
  have hν0 : 0 < ν := by positivity
  have hνC : ν * C₂ ≤ 1 := by
    have h1 : ν ≤ 1 / C₂ := min_le_right _ _
    rwa [le_div_iff₀ hC₂0] at h1
  have hν1 : ν ≤ 1 := (min_le_right _ _).trans ((div_le_one hC₂0).2 hC₂)
  have hν2 : 2 * ν ≤ ρ₂ := by
    have h1 : ν ≤ ρ₂ / 2 := min_le_left _ _
    linarith
  -- small discs
  obtain ⟨ρ₃, hρ₃, -, -, g3⟩ := exists_uniform_const_finite (ι := κ)
    (P := fun i ρ _ => ∀ x ∈ K i.1, ∀ s ∈ ball (0 : Model d) ρ, ‖leafMap h (D i.1) x s‖ ≤ ν ∧
      h ((D i.1).e x s) ∈ (extChartAt (𝓡 (2 * d + 1)) (h i.1)).source)
    (fun i ρ ρ' _ _ hρ _ h x hx s hs => h x hx s (ball_subset_ball hρ hs))
    (fun i => by
      obtain ⟨ρ, hρ, -, h1⟩ := exists_leafMap_small hh (D i.1) (hK i.1) (hgood i.1).isOpen (hKW i.1)
        (hgood i.1).sub (fun x hx => (hgood i.1).sub' ((hgood i.1).maps x hx)) hν0
      exact ⟨ρ, hρ, 0, h1⟩)
  obtain ⟨ρ₄, hρ₄, -, -, g4⟩ := exists_uniform_const_finite (ι := κ × κ)
    (P := fun q ρ _ => ρ ≤ 1 ∧ ∀ x ∈ K q.1.1, ∀ T, 0 ≤ T → A.flow T x ∈ K q.2.1 →
      ∀ s ∈ ball (0 : Model d) ρ, ‖plaqueMap (D q.1.1) (D q.2.1) T x s‖ < min ρ₁ ρ₃ ∧
        A.flow T ((D q.1.1).e x s) =
          (D q.2.1).e (A.flow T x) (plaqueMap (D q.1.1) (D q.2.1) T x s))
    (fun q ρ ρ' _ _ hρ _ h => ⟨hρ.trans h.1, fun x hx T hT hy s hs =>
      h.2 x hx T hT hy s (ball_subset_ball hρ hs)⟩)
    (fun q => by
      obtain ⟨ρ, hρ, hρ1, h1⟩ := exists_plaqueMap_eq (D q.1.1) (D q.2.1) (r := min ρ₁ ρ₃)
        (by positivity)
      exact ⟨ρ, hρ, 0, hρ1, fun x hx T hT hy s hs => h1 x ((hgood q.1.1).sub (hKW _ hx)) T hT
        ((hgood q.2.1).sub (hKW _ hy)) s hs⟩)
  obtain ⟨ρ₅, hρ₅, -, -, g5⟩ := exists_uniform_const_finite (ι := κ)
    (P := fun i ρ _ => ∀ x ∈ K i.1, ∀ T, 0 < T → A.flow T x = x → ∀ s ∈ ball (0 : Model d) ρ,
      ContMDiffAt (𝓡 d) (𝓡 (2 * d + 1)) k (fun s => h ((D i.1).e x s)) s)
    (fun i ρ ρ' _ _ hρ _ h x hx T hT hp s hs => h x hx T hT hp s (ball_subset_ball hρ hs))
    (fun i => by
      obtain ⟨ρ, hρ, -, h1⟩ := exists_spread (D i.1) hconj
      have hU : K i.1 ⊆ (D i.1).U := (hKW i.1).trans (hgood i.1).sub
      exact ⟨ρ, hρ, 0, fun x hx T hT hp s hs => h1 x (hU hx) T hT hp k
        (hper i.1 x (hU hx) T hT hp k) s hs⟩)
  -- the scale of the source
  set α₀ := Real.exp (-(lam * (2 * Tm))) ^ k with hα₀
  have hα₀0 : 0 < α₀ := by positivity
  set ρ := min (min (min ρ₁ ρ₂) (min ρ₃ ρ₄)) (min (min ρ₅ (α₀ / C₂)) 1) / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have r1 : 2 * ρ ≤ min (min ρ₁ ρ₂) (min ρ₃ ρ₄) := by
    have := min_le_left (min (min ρ₁ ρ₂) (min ρ₃ ρ₄)) (min (min ρ₅ (α₀ / C₂)) 1)
    linarith
  have r2 : 2 * ρ ≤ min (min ρ₅ (α₀ / C₂)) 1 := by
    have := min_le_right (min (min ρ₁ ρ₂) (min ρ₃ ρ₄)) (min (min ρ₅ (α₀ / C₂)) 1)
    linarith
  have rρ₁ : 2 * ρ ≤ ρ₁ := r1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have rρ₂ : 2 * ρ ≤ ρ₂ := r1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have rρ₃ : 2 * ρ ≤ ρ₃ := r1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have rρ₄ : 2 * ρ ≤ ρ₄ := r1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have rρ₅ : 2 * ρ ≤ ρ₅ := r2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have rα : ρ * C₂ ≤ α₀ := by
    have h1 : 2 * ρ ≤ α₀ / C₂ := r2.trans ((min_le_left _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ hC₂0] at h1
    nlinarith
  have rρ1 : ρ ≤ 1 := by
    have h1 : 2 * ρ ≤ 1 := r2.trans (min_le_right _ _)
    linarith
  have hsc : ∀ {r : ℝ} {s : Model d}, 2 * ρ ≤ r → ‖s‖ < 2 → ρ • s ∈ ball (0 : Model d) r := by
    intro r s hr hs
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hρ0.le]
    nlinarith
  -- interpolation for the lower orders
  obtain ⟨Ci, hCi, hint⟩ := exists_interpolation (Model d) (Model (2 * d + 1)) k hk1
  set C₃ := max 1 ((Ci * (1 + 1) ^ (1 / (k : ℝ))) ^ k) with hC₃
  have hbase : 1 ≤ Ci * (1 + 1 : ℝ) ^ (1 / (k : ℝ)) :=
    one_le_mul_of_one_le_of_one_le hCi (Real.one_le_rpow (by norm_num) (by positivity))
  refine ⟨ρ / 2, by positivity, ν * ρ⁻¹ ^ k * C₃, fun x hx => ?_⟩
  rintro ⟨T', hT', hxT'⟩
  obtain ⟨T, n, m', hTlo, hThi, hn, hnT⟩ := exists_commensurable hTm0 hT'
  have hT0 : 0 < T := hTm0.trans_le hTlo
  have hTI : T ∈ Icc Tm (2 * Tm) := ⟨hTlo, hThi⟩
  have hxn : A.flow (n * T) x = x := by rw [hnT]; exact flow_natMul_periodic hxT' m'
  have hn0 : 0 < n := hn
  have : NeZero n := ⟨hn0.ne'⟩
  -- the orbit
  let y : Fin n → M := fun j => A.flow (j * T) x
  let σ : Fin n → Fin n := fun j => ⟨(j + 1) % n, Nat.mod_lt _ hn0⟩
  have hσ : ∀ j, y (σ j) = A.flow T (y j) := by
    intro j
    have h1 : A.flow T (y j) = A.flow (((j : ℕ) + 1 : ℕ) * T) x := by
      simp only [y]
      rw [← A.flow.map_add]
      congr 1
      push_cast
      ring
    rw [h1]
    simp only [y, σ]
    rcases Nat.lt_or_ge ((j : ℕ) + 1) n with h2 | h2
    · rw [Nat.mod_eq_of_lt h2]
    · have h3 : (j : ℕ) + 1 = n := le_antisymm j.2 h2
      rw [h3, Nat.mod_self, hxn]
      simp
  have hyper : ∀ j, A.flow (n * T) (y j) = y j := by
    intro j
    simp only [y]
    rw [← A.flow.map_add, add_comm, A.flow.map_add, hxn]
  have hnT0 : 0 < (n : ℝ) * T := by positivity
  let j₀ : Fin n := ⟨0, hn0⟩
  have hy₀ : y j₀ = x := by simp [y, j₀]
  choose c' hc' using hcov
  let c : Fin n → κ := fun j => if j = j₀ then i₀ else c' (y j)
  have hc₀ : c j₀ = i₀ := ite_eq_left rfl
  have hc : ∀ j, y j ∈ K (c j).1 := by
    intro j
    by_cases hj : j = j₀
    · rw [hj, hc₀, hy₀]; exact hx
    · simp only [c, ite_eq_right hj]; exact hc' _
  have hc2 : ∀ j, A.flow T (y j) ∈ K (c (σ j)).1 := fun j => by rw [← hσ]; exact hc _
  -- the rescaled maps
  let H : Fin n → Model d → Model (2 * d + 1) := fun j s =>
    ν⁻¹ • leafMap h (D (c j).1) (y j) (ρ • s)
  let Aa : Fin n → Model d → Model d := fun j s =>
    ρ⁻¹ • plaqueMap (D (c j).1) (D (c (σ j)).1) T (y j) (ρ • s)
  let Bb : Fin n → Model (2 * d + 1) → Model (2 * d + 1) := fun j v =>
    ν⁻¹ • backMap B h (c j).1 (c (σ j)).1 (y j) (A.flow T (y j)) T (ν • v)
  have hνinv : |ν⁻¹| = ν⁻¹ := abs_of_pos (inv_pos.2 hν0)
  have hρinv : |ρ⁻¹| = ρ⁻¹ := abs_of_pos (inv_pos.2 hρ0)
  have hexpT : Real.exp (-(lam * (2 * Tm))) ≤ Real.exp (-(lam * T)) := by
    refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hThi hlam0.le))
  -- smoothness of the maps on the plaques
  have hHs : ∀ j, ∀ s : Model d, ‖s‖ < 2 → ContDiffAt ℝ k (H j) s := by
    intro j s hs
    have h1 := g5 (c j) (y j) (hc j) (n * T) hnT0 (hyper j) (ρ • s) (hsc rρ₅ hs)
    have h2 := (g3 (c j) (y j) (hc j) (ρ • s) (hsc rρ₃ hs)).2
    have h3 : ContMDiffAt (𝓡 (2 * d + 1)) 𝓘(ℝ, Model (2 * d + 1)) k
        (extChartAt (𝓡 (2 * d + 1)) (h (c j).1)) (h ((D (c j).1).e (y j) (ρ • s))) :=
      (contMDiffAt_extChartAt' (n := ∞) (by simpa using h2)).of_le
        (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
    have h4 : ContDiffAt ℝ k (leafMap h (D (c j).1) (y j)) (ρ • s) :=
      (h3.comp (ρ • s) h1).contDiffAt.sub contDiffAt_const
    exact (h4.comp s (contDiff_const_smul ρ).contDiffAt).const_smul ν⁻¹
  have hball1 : ∀ {s : Model d}, s ∈ ball (0 : Model d) 1 → ‖s‖ < 2 := fun hs => by
    rw [mem_ball_zero_iff] at hs; linarith
  -- the first derivative of the maps between plaques
  have hAd : ∀ j, ∀ s ∈ ball (0 : Model d) 1,
      ‖fderiv ℝ (plaqueMap (D (c j).1) (D (c (σ j)).1) T (y j)) (ρ • s)‖ ≤
        C₀ * Real.exp (-(lam * T)) := by
    intro j s hs
    have hs2 := hball1 hs
    obtain ⟨f1, f2, f3⟩ := g1 (c j)
    obtain ⟨f1', f2', f3'⟩ := g1 (c (σ j))
    have hxW := hKW _ (hc j)
    have hyW := hKW _ (hc2 j)
    obtain ⟨e1, e2⟩ := (g4 (c j, c (σ j))).2 (y j) (hc j) T hT0.le (hc2 j) (ρ • s) (hsc rρ₄ hs2)
    obtain ⟨e3, e4⟩ := (hgood (c j).1).plaque (y j) hxW (ρ • s) (hsc (rρ₁.trans f1) hs2)
    have e5 : plaqueMap (D (c j).1) (D (c (σ j)).1) T (y j) (ρ • s) ∈
        ball (0 : Model d) (ρg (c (σ j)).1) :=
      mem_ball_zero_iff.2 (e1.trans_le ((min_le_left _ _).trans f1'))
    obtain ⟨-, e6⟩ := (hgood (c (σ j)).1).plaque _ hyW _ e5
    have e7 : ∀ (z : M), z = (D (c (σ j)).1).e (A.flow T (y j))
        (plaqueMap (D (c j).1) (D (c (σ j)).1) T (y j) (ρ • s)) →
        ∀ v : TangentSpace (𝓡 (2 * d + 1)) z, ‖dch (c (σ j)).1 v‖ ≤ C₁ * A.nrm v := by
      rintro _ rfl v
      exact (e6 v).1.trans (mul_le_mul_of_nonneg_right f2' (A.nrm_nonneg v))
    have e8 : A.flow T ((D (c j).1).e (y j) (ρ • s)) ∈
        (extChartAt (𝓡 (2 * d + 1)) (c (σ j)).1).source := by
      rw [e2]
      exact (D (c (σ j)).1).mem_source ((hgood _).sub hyW)
        (ball_subset_ball (hgood (c (σ j)).1).ρ_le e5)
    have e9 := norm_fderiv_plaqueMap_le (D (c j).1) (D (c (σ j)).1) hT0.le ((hgood _).sub hxW)
      ((hgood _).sub hyW) (hsc (rρ₄.trans (g4 (c j, c (σ j))).1) hs2) hC₁ hC₁ (e3.trans f2)
      (fun v => (e4 v).2.trans (mul_le_mul_of_nonneg_right f2 (norm_nonneg _))) (e7 _ e2) e8
    refine e9.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    refine le_trans (mul_le_mul_of_nonneg_right f3' (by positivity)) (le_max_left _ _)
  have hTm₁ : C₀ * Real.exp (-(lam * T)) < 1 / 2 := hT₁ T ((le_max_right _ _).trans hTlo)
  have hC₀0 : 0 < C₀ := by linarith
  -- the maps between plaques, rescaled
  have hAs := fun j => (((g2 (c j, c (σ j)) T hTI (y j) (hc j) (hc2 j)).1.mono le_rfl
    (ball_subset_ball rρ₂)).scale (c₁ := ρ⁻¹) (t := ball (0 : Model d) 2) hρ0.le
      fun s hs => hsc le_rfl (mem_ball_zero_iff.1 hs))
  have hA1 : ∀ j, ∀ s ∈ ball (0 : Model d) 1, ‖fderiv ℝ (Aa j) s‖ ≤ C₀ * Real.exp (-(lam * T)) := by
    intro j s hs
    have h1 := (hAs j s (mem_ball_zero_iff.2 (hball1 hs))).1
    have h2 : ContDiffAt ℝ 1 (plaqueMap (D (c j).1) (D (c (σ j)).1) T (y j)) (ρ • s) :=
      ((g2 (c j, c (σ j)) T hTI (y j) (hc j) (hc2 j)).1 _ (hsc rρ₂ (hball1 hs))).1.of_le
        (by exact_mod_cast hk1)
    have h3 := norm_iteratedFDeriv_scale_le
      (f := plaqueMap (D (c j).1) (D (c (σ j)).1) T (y j)) (c₁ := ρ⁻¹) (i := 1) (s := s) hρ0.le h2
    rw [norm_iteratedFDeriv_one, norm_iteratedFDeriv_one, hρinv, pow_one,
      inv_mul_cancel₀ hρ0.ne', one_mul] at h3
    exact h3.trans (hAd j s hs)
  have hA0 : ∀ j, Aa j 0 = 0 := by
    intro j
    simp only [Aa, smul_zero]
    rw [plaqueMap_zero _ _ ((hgood _).sub (hKW _ (hc j))), smul_zero]
  have hAhalf : ∀ j, ∀ s ∈ ball (0 : Model d) 1, ‖Aa j s‖ < 1 / 2 := by
    intro j s hs
    have h1 := (convex_ball (0 : Model d) 1).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z hz => (hAs j z (mem_ball_zero_iff.2 (hball1 hz))).1.differentiableAt
        (by exact_mod_cast (by omega : k ≠ 0))) (hA1 j) (mem_ball_self one_pos) hs
    change ‖Aa j s - Aa j 0‖ ≤ _ at h1
    rw [hA0, sub_zero, sub_zero] at h1
    refine h1.trans_lt ?_
    rw [mem_ball_zero_iff] at hs
    have h2 : 0 ≤ C₀ * Real.exp (-(lam * T)) := by positivity
    nlinarith [norm_nonneg s]
  have hA2 : ∀ j i, 2 ≤ i → i ≤ k → ∀ s ∈ ball (0 : Model d) 1,
      ‖iteratedFDeriv ℝ i (Aa j) s‖ ≤ (C₀ * Real.exp (-(lam * T))) ^ k := by
    intro j i hi hik s hs
    refine ((hAs j s (mem_ball_zero_iff.2 (hball1 hs))).2 i hik).trans ?_
    have h1 : |ρ⁻¹| * ρ ^ i * C₂ ≤ ρ * C₂ := by
      refine mul_le_mul_of_nonneg_right ?_ hC₂0.le
      rw [hρinv]
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 2 := ⟨i - 2, by omega⟩
      have h2 : ρ⁻¹ * ρ ^ (i' + 2) = ρ ^ i' * ρ := by
        rw [pow_succ, pow_succ]
        field_simp
      rw [h2]
      exact mul_le_of_le_one_left hρ0.le (pow_le_one₀ hρ0.le rρ1)
    refine h1.trans (rα.trans ?_)
    refine pow_le_pow_left₀ (Real.exp_pos _).le (hexpT.trans ?_) k
    exact le_mul_of_one_le_left (Real.exp_pos _).le hC₀1
  -- the backward maps, rescaled
  have hscν : ∀ {v : Model (2 * d + 1)}, v ∈ ball (0 : Model (2 * d + 1)) 2 →
      ν • v ∈ ball (0 : Model (2 * d + 1)) ρ₂ := by
    intro v hv
    rw [mem_ball_zero_iff] at hv ⊢
    rw [norm_smul, Real.norm_of_nonneg hν0.le]
    nlinarith
  have hBs := fun j => ((g2 (c j, c (σ j)) T hTI (y j) (hc j) (hc2 j)).2.1.scale (c₁ := ν⁻¹)
    (t := ball (0 : Model (2 * d + 1)) 2) hν0.le fun v hv => hscν hv)
  have hexpL : 1 ≤ Real.exp (Lam * T) := Real.one_le_exp (by positivity)
  have hB1 : ∀ j, ∀ v ∈ ball (0 : Model (2 * d + 1)) 2, ‖fderiv ℝ (Bb j) v‖ ≤
      C₀ * Real.exp (Lam * T) := by
    intro j v hv
    have h2 : ContDiffAt ℝ 1 (backMap B h (c j).1 (c (σ j)).1 (y j) (A.flow T (y j)) T) (ν • v) :=
      ((g2 (c j, c (σ j)) T hTI (y j) (hc j) (hc2 j)).2.1 _ (hscν hv)).1.of_le
        (by exact_mod_cast hk1)
    have h3 := norm_iteratedFDeriv_scale_le
      (f := backMap B h (c j).1 (c (σ j)).1 (y j) (A.flow T (y j)) T) (c₁ := ν⁻¹) (i := 1) (s := v)
      hν0.le h2
    rw [norm_iteratedFDeriv_one, norm_iteratedFDeriv_one, hνinv, pow_one,
      inv_mul_cancel₀ hν0.ne', one_mul] at h3
    refine h3.trans ?_
    obtain ⟨z, hz, hz2, hz3⟩ :=
      (g2 (c j, c (σ j)) T hTI (y j) (hc j) (hc2 j)).2.2 (ν • v) (hscν hv)
    have h4 : fderiv ℝ (backMap B h (c j).1 (c (σ j)).1 (y j) (A.flow T (y j)) T) (ν • v) =
        fderiv ℝ (fun m => B.flowChart (h (c (σ j)).1) (h (c j).1) (-T, m))
          (extChartAt (𝓡 (2 * d + 1)) (h (c (σ j)).1) z) := by
      have h5 : backMap B h (c j).1 (c (σ j)).1 (y j) (A.flow T (y j)) T = fun m =>
          (fun m => B.flowChart (h (c (σ j)).1) (h (c j).1) (-T, m))
            (extChartAt (𝓡 (2 * d + 1)) (h (c (σ j)).1) (h (A.flow T (y j))) + m) -
          extChartAt (𝓡 (2 * d + 1)) (h (c j).1) (h (y j)) := rfl
      rw [h5, fderiv_sub_const]
      refine (fderiv_comp_add_left (𝕜 := ℝ)
        (f := fun m => B.flowChart (h (c (σ j)).1) (h (c j).1) (-T, m)) _).trans ?_
      rw [hz3]
    rw [h4]
    have h5 : ∀ w : TangentSpace (𝓡 (2 * d + 1)) z,
        B.nrm (mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) (B.flow (-T)) z w) ≤
          G * Real.exp (Lam * T) * B.nrm w := by
      intro w
      have h6 := hgrow T hT0.le z w
      rw [B.reverse_nrm, B.reverse_nrm] at h6
      exact h6
    have f2 := (g1 (c j)).2.1
    have f2' := (g1 (c (σ j))).2.1
    have h6 := B.norm_fderiv_flowChart_le hC₁ (by positivity : 0 ≤ G * Real.exp (Lam * T))
      ((hgood _).sub' hz) ((hgood _).sub' hz2)
      (fun w => ((hgood (c (σ j)).1).target z hz w).2.trans
        (mul_le_mul_of_nonneg_right f2' (norm_nonneg _)))
      (fun w => ((hgood (c j).1).target _ hz2 w).1.trans
        (mul_le_mul_of_nonneg_right f2 (B.nrm_nonneg _))) h5
    refine h6.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  have hB0 : ∀ j, Bb j 0 = 0 := by
    intro j
    have h1 : h (A.flow T (y j)) ∈ (extChartAt (𝓡 (2 * d + 1)) (h (c (σ j)).1)).source :=
      (hgood _).sub' ((hgood _).maps _ (hKW _ (hc2 j)))
    simp only [Bb, smul_zero, backMap, add_zero, flowChart]
    rw [(extChartAt (𝓡 (2 * d + 1)) (h (c (σ j)).1)).left_inv h1, hconj, ← B.flow.map_add]
    simp
  have hBall : ∀ j i, i ≤ k → ∀ v ∈ closedBall (0 : Model (2 * d + 1)) 1,
      ‖iteratedFDeriv ℝ i (Bb j) v‖ ≤ C₀ * Real.exp (Lam * T) := by
    intro j i hik v hv
    have hv2 : v ∈ ball (0 : Model (2 * d + 1)) 2 := closedBall_subset_ball one_lt_two hv
    have hbig : 1 ≤ C₀ * Real.exp (Lam * T) := one_le_mul_of_one_le_of_one_le hC₀1 hexpL
    rcases i with _ | _ | i
    · rw [norm_iteratedFDeriv_zero]
      have h1 := (convex_ball (0 : Model (2 * d + 1)) 2).norm_image_sub_le_of_norm_fderiv_le
          (𝕜 := ℝ)
        (fun z hz => (hBs j z hz).1.differentiableAt (by exact_mod_cast (by omega : k ≠ 0))) (hB1 j)
        (mem_ball_self two_pos) hv2
      change ‖Bb j v - Bb j 0‖ ≤ _ at h1
      rw [hB0, sub_zero, sub_zero] at h1
      exact h1.trans (mul_le_of_le_one_right (by positivity) (mem_closedBall_zero_iff.1 hv))
    · rw [zero_add, norm_iteratedFDeriv_one]
      exact hB1 j v hv2
    · refine ((hBs j v hv2).2 _ hik).trans (le_trans ?_ hbig)
      have h2 : |ν⁻¹| * ν ^ (i + 1 + 1) * C₂ = ν ^ i * (ν * C₂) := by
        rw [hνinv, pow_succ, pow_succ]
        field_simp
      rw [h2]
      exact mul_le_one₀ (pow_le_one₀ hν0.le hν1) (by positivity) hνC
  -- the values and the relation
  have hH0 : ∀ j, ∀ s ∈ ball (0 : Model d) 1, ‖H j s‖ ≤ 1 := by
    intro j s hs
    have h1 := (g3 (c j) (y j) (hc j) (ρ • s) (hsc rρ₃ (hball1 hs))).1
    simp only [H]
    rw [norm_smul, Real.norm_eq_abs, hνinv, inv_mul_le_iff₀ hν0, mul_one]
    exact h1
  have hrel : ∀ j, ∀ s ∈ ball (0 : Model d) 1, H j s = Bb j (H (σ j) (Aa j s)) := by
    intro j s hs
    obtain ⟨e1, e2⟩ := (g4 (c j, c (σ j))).2 (y j) (hc j) T hT0.le (hc2 j) (ρ • s)
      (hsc rρ₄ (hball1 hs))
    have e3 := (g3 (c (σ j)) (A.flow T (y j)) (hc2 j) _
      (mem_ball_zero_iff.2 (e1.trans_le (min_le_right _ _)))).2
    have e4 := leafMap_eq B hconj (D (c j).1) (D (c (σ j)).1) e2 e3
    simp only [H, Bb, Aa]
    rw [smul_smul ρ, mul_inv_cancel₀ hρ0.ne', one_smul, smul_smul ν, mul_inv_cancel₀ hν0.ne',
      one_smul, hσ, ← e4]
  have hHb : ∀ j, ∃ M₁, ∀ s ∈ ball (0 : Model d) 1, ‖iteratedFDeriv ℝ k (H j) s‖ ≤ M₁ := by
    intro j
    have h1 : ContinuousOn (iteratedFDeriv ℝ k (H j)) (closedBall 0 1) := by
      intro s hs
      have hs2 : ‖s‖ < 2 := by rw [mem_closedBall_zero_iff] at hs; linarith
      exact (((hHs j s hs2).iteratedFDeriv_right (m := 0) (i := k)
          (by simp)).continuousAt).continuousWithinAt
    obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : Model d) 1).exists_bound_of_continuousOn h1
    exact ⟨M₁, fun s hs => hM₁ s (ball_subset_closedBall hs)⟩
  -- the theorem on cycles
  have hfin := hcycle T ((le_max_left _ _).trans hTlo) (Fin n) σ H Aa Bb
    (fun j s hs => (hHs j s (hball1 hs)).contDiffWithinAt) hH0 hHb
    (fun j s hs => (hAs j s (mem_ball_zero_iff.2 (hball1 hs))).1.contDiffWithinAt) hAhalf
    (fun j s hs => by rw [norm_iteratedFDeriv_one]; exact hA1 j s hs) hA2
    (fun j v hv => (hBs j v hv).1.contDiffWithinAt) hBall hrel j₀
  -- back to the unscaled map
  have hbdd : BddDeriv k C₃ (H j₀) (ball 0 (1 / 2)) := by
    intro s hs
    rw [mem_ball_zero_iff] at hs
    have hsub : ball s (1 / 2) ⊆ ball (0 : Model d) 1 := by
      refine ball_subset_ball' ?_
      rw [dist_zero_right]
      linarith
    refine ⟨hHs j₀ s (by linarith), fun i hi => ?_⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [norm_iteratedFDeriv_zero]
      exact (hH0 j₀ s (mem_ball_zero_iff.2 (by linarith))).trans (le_max_left _ _)
    · have h1 := hint (H j₀) s 1 zero_le_one
        (fun z hz => (hHs j₀ z (hball1 (hsub hz))).contDiffWithinAt)
        (fun z hz => hH0 j₀ z (hsub hz)) (fun z hz => hfin z (hsub hz)) i hi0 hi
      exact h1.trans ((pow_le_pow_right₀ hbase hi).trans (le_max_right _ _))
  have hback := hbdd.scale (c₁ := ν) (c₂ := ρ⁻¹) (t := ball (0 : Model d) (ρ / 2))
    (inv_pos.2 hρ0).le (fun s hs => by
      rw [mem_ball_zero_iff] at hs ⊢
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hρ0).le, inv_mul_lt_iff₀ hρ0]
      linarith)
  have heq : (fun s => ν • H j₀ (ρ⁻¹ • s)) = leafMap h (D p) x := by
    funext s
    simp only [H]
    rw [smul_smul, mul_inv_cancel₀ hν0.ne', one_smul, smul_smul, mul_inv_cancel₀ hρ0.ne', one_smul,
      hy₀, hc₀]
  rw [heq] at hback
  have h1ρ : 1 ≤ ρ⁻¹ := (one_le_inv₀ hρ0).2 rρ1
  refine BddDeriv.of_le (k := k) (fun s hs => ⟨(hback s hs).1, fun i hi => ?_⟩) hmk
  refine ((hback s hs).2 i hi).trans ?_
  rw [abs_of_pos hν0]
  have hC₃0 : 0 ≤ C₃ := zero_le_one.trans (le_max_left _ _)
  have := pow_le_pow_right₀ h1ρ hi
  gcongr

end ContactFlow

end ContactRigidity
