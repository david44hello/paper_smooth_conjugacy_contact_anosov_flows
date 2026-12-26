-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Global.PlaqueMaps

/-!
# Strong and weak plaques

A plaque through a point of a plaque is, near its centre, a piece of the first plaque, also after a
translation by the flow. The derivative of the weak plaques `(t, s) ↦ φ^t (e x s)` is injective, and
its range is transverse to the unstable plaques.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open TauCeti Bundle Metric Set Filter

namespace ContactRigidity

universe u

section Asym

variable {M : Type*} [MetricSpace M] {φ : Flow ℝ M}

theorem AsymClose.trans {ε ε' : ℝ} {x y z : M} (h : AsymClose φ ε x y) (h' : AsymClose φ ε' y z) :
    AsymClose φ (ε + ε') x z := by
  refine ⟨fun t ht => (dist_triangle _ _ _).trans (add_le_add (h.1 t ht) (h'.1 t ht)), ?_⟩
  exact squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_triangle _ _ _)
    (by simpa using h.2.add h'.2)

/-- The flow for times in `[-1, 1]` is uniformly equicontinuous. -/
theorem exists_dist_flow_lt [CompactSpace M] (φ : Flow ℝ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ T : ℝ, |T| ≤ 1 → ∀ a b, dist a b < δ → dist (φ T a) (φ T b) < ε := by
  have h1 : Continuous (fun q : Icc (-1 : ℝ) 1 × M => φ q.1 q.2) :=
    φ.continuous (continuous_subtypeVal.comp continuous_fst) continuous_snd
  obtain ⟨δ, hδ, h2⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous h1) ε hε
  refine ⟨δ, hδ, fun T hT a b hab => ?_⟩
  refine h2 (a := (⟨T, abs_le.1 hT⟩, a)) (b := (⟨T, abs_le.1 hT⟩, b)) ?_
  rw [Prod.dist_eq]
  exact max_lt (by simpa using hδ) hab

/-- Translation by a bounded time preserves asymptotic closeness. -/
theorem exists_asymClose_flow [CompactSpace M] (φ : Flow ℝ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ T : ℝ, |T| ≤ 1 → ∀ a b, AsymClose φ δ a b → AsymClose φ ε (φ T a) (φ T b) := by
  obtain ⟨δ, hδ, h1⟩ := exists_dist_flow_lt φ hε
  have hcomm : ∀ t T a, φ t (φ T a) = φ T (φ t a) := fun t T a => by
    rw [← φ.map_add, ← φ.map_add, add_comm]
  refine ⟨δ / 2, by positivity, fun T hT a b hab => ⟨fun t ht => ?_, ?_⟩⟩
  · rw [hcomm, hcomm t]
    exact (h1 T hT _ _ ((hab.1 t ht).trans_lt (by linarith))).le
  · rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨δ', hδ', h2⟩ := exists_dist_flow_lt φ hη
    filter_upwards [Metric.tendsto_nhds.1 hab.2 δ' hδ'] with t ht
    rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg] at ht ⊢
    rw [hcomm, hcomm t]
    exact h2 T hT _ _ ht

end Asym

section Translate

variable {n k : ℕ} {M : Type u} [MetricSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] {φ : Flow ℝ M}
  {R : (x : M) → TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x} {x₀ : M}
  (D : PlaqueData φ R x₀ k)

theorem PlaqueData.continuousAt_e_right {x : M} (hx : x ∈ D.U) {s : Model k}
    (hs : s ∈ ball (0 : Model k) 1) : ContinuousAt (D.e x) s :=
  (D.contMDiffOn_e hx).continuousOn.continuousAt (isOpen_ball.mem_nhds hs)

/-- **Translation.** If the point `x' = φ^T (e x s)` is a centre, then the plaque of `x'` is, near
its centre, the image under `φ^T` of a piece of the plaque of `x`. -/
theorem PlaqueData.exists_translate_flow [CompactSpace M] : ∃ ρ > 0, ρ ≤ 1 ∧ ∀ x ∈ D.U, ∀ T : ℝ,
    |T| ≤ 1 → ∀ s : Model k, ‖s‖ < ρ → φ T (D.e x s) ∈ D.U → ∃ σ : Model k → Model k,
      Tendsto σ (𝓝 0) (𝓝 s) ∧
        ∀ᶠ s' in 𝓝 0, φ T (D.e x (σ s')) = D.e (φ T (D.e x s)) s' := by
  obtain ⟨δ, hδ, h1⟩ := D.exists_of_asymClose one_pos
  obtain ⟨δ₁, hδ₁, h2⟩ := exists_asymClose_flow φ (half_pos hδ)
  obtain ⟨ρ, hρ, hρ1, h3⟩ := D.exists_asymClose (lt_min (half_pos hδ) hδ₁)
  refine ⟨ρ, hρ, hρ1, fun x hx T hT s hs hx' => ?_⟩
  set x' := φ T (D.e x s) with hx'def
  have hback : φ (-T) x' = D.e x s := by
    rw [hx'def, ← φ.map_add, neg_add_cancel, φ.map_zero_apply]
  have hs1 : s ∈ ball (0 : Model k) 1 := mem_ball_zero_iff.2 (hs.trans_le hρ1)
  refine ⟨fun s' => D.Q (extChartAt (𝓡 n) x₀ (φ (-T) (D.e x' s'))) -
    D.Q (extChartAt (𝓡 n) x₀ x), ?_, ?_⟩
  · have h4 : ContinuousAt (fun s' => φ (-T) (D.e x' s')) 0 :=
      ContinuousAt.comp (φ.continuous continuous_const continuous_id).continuousAt
        (D.continuousAt_e_right hx' (mem_ball_self one_pos))
    have h5 : φ (-T) (D.e x' 0) = D.e x s := by rw [D.family.centre x' hx', hback]
    have h6 : ContinuousAt (extChartAt (𝓡 n) x₀) (φ (-T) (D.e x' 0)) := by
      rw [h5]
      exact continuousAt_extChartAt' (D.mem_source hx hs1)
    have h7 : ContinuousAt (fun s' => D.Q (extChartAt (𝓡 n) x₀ (φ (-T) (D.e x' s'))) -
        D.Q (extChartAt (𝓡 n) x₀ x)) 0 :=
      (D.Q.continuous.continuousAt.comp
        (ContinuousAt.comp (f := fun s' => φ (-T) (D.e x' s')) (x := (0 : Model k)) h6 h4)).sub
        continuousAt_const
    have h8 := h7.tendsto
    rwa [h5, D.family.graph x hx s hs1, add_sub_cancel_left] at h8
  · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (x := (0 : Model k)) hρ)] with s' hs'
    have h4 := (h3 x hx s hs).mono (min_le_left _ _)
    have h5 := h2 (-T) (by rwa [abs_neg]) _ _
      ((h3 x' hx' s' (mem_ball_zero_iff.1 hs')).mono (min_le_right _ _))
    rw [hback] at h5
    obtain ⟨σ, hσ, h6⟩ := h1 x hx _ ((h4.trans h5).mono (add_halves δ).le)
    have h7 := D.family.graph x hx σ (mem_ball_zero_iff.2 hσ)
    rw [h6] at h7
    rw [h7, add_sub_cancel_left, h6, ← φ.map_add, add_neg_cancel, φ.map_zero_apply]

/-- The derivative of a plaque in the chart. -/
theorem PlaqueData.fderiv_c {x : M} (hx : x ∈ D.U) {s : Model k} (hs : s ∈ ball (0 : Model k) 1)
    (v : Model k) : fderiv ℝ (D.c x) s v = mvfderiv (𝓡 n) (extChartAt (𝓡 n) x₀) (D.e x s)
      (mfderiv (𝓡 k) (𝓡 n) (D.e x) s v) := by
  have he : MDifferentiableAt (𝓡 k) (𝓡 n) (D.e x) s :=
    ((D.contMDiffOn_e hx).contMDiffAt (isOpen_ball.mem_nhds hs)).mdifferentiableAt (by simp)
  have hχ : MDifferentiableAt (𝓡 n) 𝓘(ℝ, Model n) (extChartAt (𝓡 n) x₀) (D.e x s) :=
    mdifferentiableAt_extChartAt (D.family.mem_source x hx s hs)
  exact DFunLike.congr_fun (hasFDerivAt_comp_curve hχ he).fderiv v

omit [IsManifold (𝓡 n) ∞ M] in
theorem PlaqueData.injective_fderiv_c {x : M} (hx : x ∈ D.U) {s : Model k}
    (hs : s ∈ ball (0 : Model k) 1) : Function.Injective (fderiv ℝ (D.c x) s) := by
  intro v w hvw
  have h6 := DFunLike.congr_fun (D.Q_comp_fderiv hx hs)
  have h7 : D.Q (fderiv ℝ (D.c x) s v) = v := h6 v
  have h8 : D.Q (fderiv ℝ (D.c x) s w) = w := h6 w
  rw [← h7, hvw]
  exact h8

end Translate

namespace ContactFlow

variable {d : ℕ} {M : Type u} [MetricSpace M] [ChartedSpace (Model (2 * d + 1)) M]
  [IsManifold (𝓡 (2 * d + 1)) ∞ M] (A : ContactFlow d M)

omit [IsManifold (𝓡 (2 * d + 1)) ∞ M] in
theorem dch_add (a : M) {x : M} (v w : TangentSpace (𝓡 (2 * d + 1)) x) :
    dch a (v + w) = dch a v + dch a w :=
  map_add (mvfderiv (𝓡 (2 * d + 1)) (extChartAt (𝓡 (2 * d + 1)) a) x) v w

theorem form_add (x : M) (v w : TangentSpace (𝓡 (2 * d + 1)) x) :
    A.form.val x ![v + w] = A.form.val x ![v] + A.form.val x ![w] :=
  (A.form.val x).map_vecCons_add ![] v w

theorem form_smul (x : M) (r : ℝ) (v : TangentSpace (𝓡 (2 * d + 1)) x) :
    A.form.val x ![r • v] = r * A.form.val x ![v] :=
  (A.form.val x).map_vecCons_smul ![] r v

theorem dch_injective {a x : M} (hx : x ∈ (extChartAt (𝓡 (2 * d + 1)) a).source) :
    Function.Injective (dch (d := d) a (x := x)) := by
  obtain ⟨e, he⟩ := isInvertible_mfderiv_extChartAt (I := 𝓡 (2 * d + 1)) hx
  intro v w hvw
  have h1 : mfderiv (𝓡 (2 * d + 1)) 𝓘(ℝ, Model (2 * d + 1)) (extChartAt (𝓡 (2 * d + 1)) a) x v =
    mfderiv (𝓡 (2 * d + 1)) 𝓘(ℝ, Model (2 * d + 1)) (extChartAt (𝓡 (2 * d + 1)) a) x w := hvw
  rw [← he] at h1
  exact e.injective h1

theorem mfderiv_flow_injective (t : ℝ) (x : M) :
    Function.Injective (mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) (A.flow t) x) := by
  have h1 : ∀ s, MDifferentiable (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) (A.flow s) := fun s =>
    (A.smooth.contMDiff_apply s).mdifferentiable (by simp)
  have h2 := mfderiv_comp x (h1 (-t) _) (h1 t x)
  have h3 : ∀ ψ : M → M, ψ = id → Function.Injective
      (mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) ψ x) := by
    rintro _ rfl
    rw [mfderiv_id]
    exact fun v w h => h
  have h4 := h3 (A.flow (-t) ∘ A.flow t) (by
    funext y
    rw [Function.comp_apply, ← A.flow.map_add, neg_add_cancel, A.flow.map_zero_apply, id])
  rw [h2] at h4
  exact Function.Injective.of_comp h4

/-- The total derivative of the flow in charts. -/
theorem fderiv_flowChart_prod {a b x : M} {t : ℝ}
    (hx : x ∈ (extChartAt (𝓡 (2 * d + 1)) a).source)
    (hy : A.flow t x ∈ (extChartAt (𝓡 (2 * d + 1)) b).source) (t' : ℝ)
    (v : TangentSpace (𝓡 (2 * d + 1)) x) :
    fderiv ℝ (A.flowChart a b) (t, extChartAt (𝓡 (2 * d + 1)) a x) (t', dch a v) =
      dch b (t' • A.form.reebVectorField (A.flow t x) +
        mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) (A.flow t) x v) := by
  have h1 : DifferentiableAt ℝ (A.flowChart a b) (t, extChartAt (𝓡 (2 * d + 1)) a x) :=
    (A.contDiffAt_flowChart hx hy 1).differentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 (2 * d + 1)) 𝓘(ℝ, Model (2 * d + 1))
      (extChartAt (𝓡 (2 * d + 1)) b) (A.flow t x) :=
          mdifferentiableAt_extChartAt (by simpa using hy)
  have h3 : fderiv ℝ (A.flowChart a b) (t, extChartAt (𝓡 (2 * d + 1)) a x) (0, dch a v) =
      dch b (mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) (A.flow t) x v) := by
    rw [← A.fderiv_flowChart hx hy v]
    have h4 := (h1.hasFDerivAt.comp (extChartAt (𝓡 (2 * d + 1)) a x)
      ((hasFDerivAt_const t _).prodMk (hasFDerivAt_id _))).fderiv
    exact (DFunLike.congr_fun h4 (dch a v)).symm
  have h5 : fderiv ℝ (A.flowChart a b) (t, extChartAt (𝓡 (2 * d + 1)) a x) (t', 0) =
      dch b (t' • A.form.reebVectorField (A.flow t x)) := by
    have h6 := h1.hasFDerivAt.comp t ((hasFDerivAt_id t).prodMk
      (hasFDerivAt_const (extChartAt (𝓡 (2 * d + 1)) a x) t))
    have h7 := (h2.hasMFDerivAt.comp t (A.smooth.integral x t)).hasFDerivAt
    have h8 : A.flowChart a b ∘ (fun τ => (id τ, extChartAt (𝓡 (2 * d + 1)) a x)) =
        extChartAt (𝓡 (2 * d + 1)) b ∘ fun τ => A.flow τ x := by
      funext τ
      simp only [Function.comp_apply, flowChart, id]
      rw [(extChartAt (𝓡 (2 * d + 1)) a).left_inv hx]
    rw [h8] at h6
    exact DFunLike.congr_fun (h6.unique h7) t'
  rw [dch_add, ← h3, ← h5, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

section Weak

variable {A} {p : M} (D : PlaqueData A.flow A.Ps p d)

/-- The weak plaque `(t, s) ↦ φ^t (e x s)` in the chart. -/
noncomputable def weak (x : M) (q : ℝ × Model d) : Model (2 * d + 1) :=
  A.flowChart p p (q.1, D.c x q.2)

theorem weak_eq {x : M} (hx : x ∈ D.U) {q : ℝ × Model d} (hq : q.2 ∈ ball (0 : Model d) 1) :
    weak D x q = extChartAt (𝓡 (2 * d + 1)) p (A.flow q.1 (D.e x q.2)) := by
  rw [weak, flowChart, ← D.e_eq hx hq]

theorem fderiv_weak {x : M} (hx : x ∈ D.U) {t : ℝ} {s : Model d} (hs : s ∈ ball (0 : Model d) 1)
    (hy : A.flow t (D.e x s) ∈ (extChartAt (𝓡 (2 * d + 1)) p).source) (t' : ℝ) (s' : Model d) :
    fderiv ℝ (weak D x) (t, s) (t', s') =
      dch p (t' • A.form.reebVectorField (A.flow t (D.e x s)) +
        mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) (A.flow t) (D.e x s)
          (mfderiv (𝓡 d) (𝓡 (2 * d + 1)) (D.e x) s s')) := by
  have hz := D.mem_source hx hs
  have h1 : DifferentiableAt ℝ (A.flowChart p p) (t, D.c x s) :=
    (A.contDiffAt_flowChart hz hy 1).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (D.c x) s :=
    ((D.contDiffOn_c hx).contDiffAt (isOpen_ball.mem_nhds hs)).differentiableAt (by simp)
  have h3 : HasFDerivAt (fun q : ℝ × Model d => (q.1, D.c x q.2))
      ((ContinuousLinearMap.fst ℝ ℝ (Model d)).prod
        ((fderiv ℝ (D.c x) s).comp (ContinuousLinearMap.snd ℝ ℝ (Model d)))) (t, s) :=
    hasFDerivAt_fst.prodMk (HasFDerivAt.comp (t, s) (g := D.c x) h2.hasFDerivAt hasFDerivAt_snd)
  have h4 := (HasFDerivAt.comp (t, s) (g := A.flowChart p p) h1.hasFDerivAt h3).fderiv
  rw [← A.fderiv_flowChart_prod hz hy]
  refine (DFunLike.congr_fun h4 (t', s')).trans ?_
  change fderiv ℝ (A.flowChart p p) (t, D.c x s) (t', fderiv ℝ (D.c x) s s') = _
  rw [D.fderiv_c hx hs]
  rfl

theorem Ps_mfderiv_e {x : M} (hx : x ∈ D.U) {s : Model d} (hs : s ∈ ball (0 : Model d) 1)
    (s' : Model d) : A.Ps (D.e x s) (mfderiv (𝓡 d) (𝓡 (2 * d + 1)) (D.e x) s s') =
      mfderiv (𝓡 d) (𝓡 (2 * d + 1)) (D.e x) s s' := by
  obtain ⟨w', hw'⟩ : mfderiv (𝓡 d) (𝓡 (2 * d + 1)) (D.e x) s s' ∈ range (A.Ps (D.e x s)) := by
    rw [← D.tangent x hx s hs]
    exact mem_range_self s'
  rw [← hw', A.Ps_idem]

/-- The vectors tangent to a weak plaque have no unstable component. -/
theorem exists_fderiv_weak_eq {x : M} (hx : x ∈ D.U) {t : ℝ} {s : Model d}
    (hs : s ∈ ball (0 : Model d) 1)
    (hy : A.flow t (D.e x s) ∈ (extChartAt (𝓡 (2 * d + 1)) p).source) (q : ℝ × Model d) :
    ∃ v : TangentSpace (𝓡 (2 * d + 1)) (A.flow t (D.e x s)),
      A.Pu _ v = 0 ∧ fderiv ℝ (weak D x) (t, s) q = dch p v := by
  refine ⟨_, ?_, fderiv_weak D hx hs hy q.1 q.2⟩
  rw [map_add, map_smul, A.Pu_reeb, smul_zero, zero_add, ← Ps_mfderiv_e D hx hs]
  have h1 := A.split.Pu_inv t (D.e x s) (A.Ps (D.e x s)
    (mfderiv (𝓡 d) (𝓡 (2 * d + 1)) (D.e x) s q.2))
  refine h1.symm.trans ?_
  have h2 : A.split.Pu (D.e x s) (A.Ps (D.e x s)
    (mfderiv (𝓡 d) (𝓡 (2 * d + 1)) (D.e x) s q.2)) = 0 := A.Pu_Ps _ _
  rw [h2, map_zero]

theorem injective_fderiv_weak [CompactSpace M] {x : M} (hx : x ∈ D.U) {t : ℝ} {s : Model d}
    (hs : s ∈ ball (0 : Model d) 1)
    (hy : A.flow t (D.e x s) ∈ (extChartAt (𝓡 (2 * d + 1)) p).source) :
    Function.Injective (fderiv ℝ (weak D x) (t, s)) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨t', s'⟩ h1
  rw [fderiv_weak D hx hs hy] at h1
  have h2 := dch_injective hy (h1.trans (map_zero (mvfderiv (𝓡 (2 * d + 1))
    (extChartAt (𝓡 (2 * d + 1)) p) (A.flow t (D.e x s)))).symm)
  have h3 : A.form.val _ ![t' • A.form.reebVectorField (A.flow t (D.e x s)) +
      mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) (A.flow t) (D.e x s)
        (mfderiv (𝓡 d) (𝓡 (2 * d + 1)) (D.e x) s s')] = t' := by
    rw [A.form_add, A.form_smul, A.form_mfderiv_flow, ← Ps_mfderiv_e D hx hs, A.form_Ps, add_zero,
      A.isContact.apply_reebVectorField, mul_one]
  have ht : t' = 0 := by
    rw [← h3, h2]
    exact (A.form.val _).map_coord_zero 0 rfl
  rw [ht, zero_smul, zero_add] at h2
  have h4 := A.mfderiv_flow_injective t _ (h2.trans (map_zero _).symm)
  have h5 := D.injective_mfderiv hx hs (h4.trans (map_zero _).symm)
  exact Prod.ext ht h5

end Weak

end ContactFlow

end ContactRigidity
