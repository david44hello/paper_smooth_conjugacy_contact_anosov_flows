-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Local.ReturnMap

/-!
# The stable and the unstable space in a strict Darboux chart

The images of the stable and the unstable space in the `(q, p)`-plane are complementary invariant
subspaces of half the dimension, contracted in positive and in negative time. A linear symplectic
map carries them to the axes.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open TauCeti Bundle Metric Set Filter Module

namespace ContactRigidity

universe u

namespace StrictChart

variable {d : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model (2 * d + 1)) M]
  [IsManifold (𝓡 (2 * d + 1)) ∞ M] {A : ContactFlow d M} {x₀ : M} (N : StrictChart A x₀)
  {t s : ℝ}

/-- The derivative of the plane part of the flow. -/
noncomputable def D (t : ℝ) : Model d × Model d →L[ℝ] Model d × Model d :=
  fderiv ℝ (N.planeFlow t) 0

/-- The `(q, p)`-part of the derivative of the chart. -/
noncomputable def dp (y : M) : TangentSpace (𝓡 (2 * d + 1)) y →L[ℝ] Model d × Model d :=
  (plane d).comp (mvfderiv (𝓡 (2 * d + 1)) N.χ y)

theorem hasFDerivAt_planeFlow (ht : A.flow t x₀ = x₀) : HasFDerivAt (N.planeFlow t) (N.D t) 0 :=
  ((N.contDiffAt_planeFlow ht).differentiableAt (by simp)).hasFDerivAt

theorem D_dp (ht : A.flow t x₀ = x₀) (v : TangentSpace (𝓡 (2 * d + 1)) x₀) :
    N.D t (N.dp x₀ v) =
      N.dp (A.flow t x₀) (mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) (A.flow t) x₀ v) := by
  have h1 : MDifferentiableAt (𝓡 (2 * d + 1)) 𝓘(ℝ, DCoord d) N.χ x₀ :=
    N.eventually_mdifferentiableAt.self_of_nhds
  have h1' : MDifferentiableAt (𝓡 (2 * d + 1)) 𝓘(ℝ, DCoord d) N.χ (A.flow t x₀) := by rwa [ht]
  have h2 : ∀ y, MDifferentiableAt (𝓡 (2 * d + 1)) 𝓘(ℝ, DCoord d) N.χ y →
      MDifferentiableAt (𝓡 (2 * d + 1)) 𝓘(ℝ, Model d × Model d) (fun z => plane d (N.χ z)) y :=
    fun y hy => (plane d).differentiableAt.mdifferentiableAt.comp y hy
  have h3 : ∀ y, MDifferentiableAt (𝓡 (2 * d + 1)) 𝓘(ℝ, DCoord d) N.χ y →
      ∀ v, mvfderiv (𝓡 (2 * d + 1)) (fun z => plane d (N.χ z)) y v = N.dp y v := by
    intro y hy v
    rw [mvfderiv_comp_fderiv (plane d).differentiableAt hy, ContinuousLinearMap.fderiv]
    rfl
  have h4 : plane d (N.χ x₀) = 0 := by rw [N.χ_zero, map_zero]
  have h5 := fderiv_apply_mvfderiv (F := N.planeFlow t) (c := fun z => plane d (N.χ z))
    (by rw [h4]; exact (N.hasFDerivAt_planeFlow ht).differentiableAt) (h2 _ h1)
    (mdifferentiable_flow t x₀) (h2 _ h1') (N.eventually_plane_χ_flow ht) v
  rw [h4, h3 _ h1, h3 _ h1'] at h5
  exact h5

theorem planeFlow_add (ht : A.flow t x₀ = x₀) (hs : A.flow s x₀ = x₀) :
    ∀ᶠ w in 𝓝 0, N.planeFlow (t + s) w = N.planeFlow t (N.planeFlow s w) := by
  have hts : A.flow (t + s) x₀ = x₀ := by rw [A.flow.map_add, hs, ht]
  have h1 : Tendsto (planeIncl d) (𝓝 0) (𝓝 0) := by
    have h2 := (planeIncl d).continuous.tendsto 0
    rwa [map_zero] at h2
  have h2 := N.tendsto_χi.comp h1
  filter_upwards [h1.eventually N.right_inv, h2.eventually (N.eventually_plane_χ_flow hs),
    h2.eventually (N.eventually_plane_χ_flow hts),
    ((tendsto_flow hs).comp h2).eventually (N.eventually_plane_χ_flow ht)] with w h3 h4 h5 h6
  have h7 : plane d (N.χ (N.χi (planeIncl d w))) = w := by
    rw [h3]
    rfl
  simp only [Function.comp_apply] at h4 h5 h6
  rw [h7] at h4 h5
  rw [h5, h4, h6, A.flow.map_add]

theorem D_add (ht : A.flow t x₀ = x₀) (hs : A.flow s x₀ = x₀) (w : Model d × Model d) :
    N.D (t + s) w = N.D t (N.D s w) := by
  have h1 : HasFDerivAt (N.planeFlow t) (N.D t) (N.planeFlow s 0) := by
    rw [N.planeFlow_zero hs]
    exact N.hasFDerivAt_planeFlow ht
  have h2 := h1.comp (0 : Model d × Model d) (N.hasFDerivAt_planeFlow hs)
  have h3 := (h2.congr_of_eventuallyEq (N.planeFlow_add ht hs)).fderiv
  exact DFunLike.congr_fun h3 w

theorem D_zero (w : Model d × Model d) : N.D 0 w = w := by
  have h1 : Tendsto (planeIncl d) (𝓝 0) (𝓝 0) := by
    have h2 := (planeIncl d).continuous.tendsto 0
    rwa [map_zero] at h2
  have h2 : N.planeFlow 0 =ᶠ[𝓝 0] id := by
    filter_upwards [h1.eventually N.right_inv] with w hw
    rw [planeFlow, chartFlow, A.flow.map_zero_apply, hw]
    rfl
  rw [D, h2.fderiv_eq, fderiv_id]
  rfl

omit N in
theorem flow_nat_mul (ht : A.flow t x₀ = x₀) (n : ℕ) : A.flow (n * t) x₀ = x₀ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ((n + 1 : ℕ) : ℝ) * t = t + n * t := by push_cast; ring
    rw [h1, A.flow.map_add, ih, ht]

theorem D_nat_mul (ht : A.flow t x₀ = x₀) (n : ℕ) (w : Model d × Model d) :
    N.D (n * t) w = (N.D t ^ n) w := by
  induction n with
  | zero => simp [N.D_zero]
  | succ n ih =>
    have h1 : ((n + 1 : ℕ) : ℝ) * t = t + n * t := by push_cast; ring
    rw [h1, N.D_add ht (flow_nat_mul ht n), ih, clm_pow_succ_apply]

/-- The derivative of the chart is bounded in terms of the length at `x₀`. -/
theorem exists_dp_le : ∃ C : ℝ, ∀ y, y = x₀ → ∀ v : TangentSpace (𝓡 (2 * d + 1)) y,
    ‖N.dp y v‖ ≤ C * A.nrm v := by
  let : RiemannianBundle (fun x : M => TangentSpace (𝓡 (2 * d + 1)) x) :=
    ⟨A.split.metric.toRiemannianMetric⟩
  have hn : ∀ (x : M) (v : TangentSpace (𝓡 (2 * d + 1)) x), ‖v‖ = A.nrm v := fun x v => by
    rw [norm_eq_sqrt_real_inner]
    rfl
  refine ⟨‖N.dp x₀‖, ?_⟩
  intro y hy
  subst hy
  intro v
  rw [← hn]
  exact (N.dp _).le_opNorm v

theorem tendsto_D (τ : ℕ → ℝ) (hτ : ∀ n, A.flow (τ n) x₀ = x₀)
    (v : TangentSpace (𝓡 (2 * d + 1)) x₀)
    (h : Tendsto (fun n => A.nrm (mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) (A.flow (τ n)) x₀ v))
      atTop (𝓝 0)) : Tendsto (fun n => N.D (τ n) (N.dp x₀ v)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := N.exists_dp_le
  refine squeeze_zero_norm (fun n => ?_) (by simpa using h.const_mul C)
  rw [N.D_dp (hτ n)]
  exact hC _ (hτ n) _

theorem eq_zero_of_dp {v : TangentSpace (𝓡 (2 * d + 1)) x₀} (h : N.dp x₀ v = 0)
    (hv : A.form.val x₀ ![v] = 0) : v = 0 := by
  have h1 := N.form_eq.self_of_nhds v
  have h2 : (N.χ x₀).2.1 = 0 := by rw [N.χ_zero]; rfl
  rw [hv, h2, inner_zero_left, sub_zero] at h1
  have h3 : (mvfderiv (𝓡 (2 * d + 1)) N.χ x₀ v).1 = 0 :=
    congrArg (fun w : Model d × Model d => w.1) h
  have h4 : (mvfderiv (𝓡 (2 * d + 1)) N.χ x₀ v).2.1 = 0 :=
    congrArg (fun w : Model d × Model d => w.2) h
  exact N.injective ((Prod.ext h3 (Prod.ext h4 h1.symm) :
    mvfderiv (𝓡 (2 * d + 1)) N.χ x₀ v = 0).trans (map_zero _).symm)

/-- The image of the range of `R` in the plane. -/
noncomputable def axis (R : TangentSpace (𝓡 (2 * d + 1)) x₀ →L[ℝ] TangentSpace (𝓡 (2 * d + 1)) x₀) :
    Submodule ℝ (Model d × Model d) :=
  LinearMap.range ((N.dp x₀).toLinearMap ∘ₗ R.toLinearMap)

theorem mem_axis {R : TangentSpace (𝓡 (2 * d + 1)) x₀ →L[ℝ] TangentSpace (𝓡 (2 * d + 1)) x₀}
    {w : Model d × Model d} : w ∈ N.axis R ↔ ∃ v, N.dp x₀ (R v) = w := Iff.rfl

theorem finrank_axis {R : TangentSpace (𝓡 (2 * d + 1)) x₀ →L[ℝ] TangentSpace (𝓡 (2 * d + 1)) x₀}
    (hR : ∀ v, A.form.val x₀ ![R v] = 0) :
    finrank ℝ (N.axis R) = finrank ℝ (LinearMap.range R.toLinearMap) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker ((N.dp x₀).toLinearMap ∘ₗ R.toLinearMap)
  have h2 := LinearMap.finrank_range_add_finrank_ker R.toLinearMap
  have h3 : LinearMap.ker ((N.dp x₀).toLinearMap ∘ₗ R.toLinearMap) =
      LinearMap.ker R.toLinearMap := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    refine ⟨fun h => N.eq_zero_of_dp h (hR v), fun h => ?_⟩
    rw [LinearMap.comp_apply, h, map_zero]
  rw [h3] at h1
  rw [axis]
  omega

/-- The image of an invariant bundle is invariant. -/
theorem D_mem_axis (ht : A.flow t x₀ = x₀)
    {R : (x : M) → TangentSpace (𝓡 (2 * d + 1)) x →L[ℝ] TangentSpace (𝓡 (2 * d + 1)) x}
    (hR : ∀ v, mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) (A.flow t) x₀ (R x₀ v) =
      R (A.flow t x₀) (mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) (A.flow t) x₀ v))
    {w : Model d × Model d} (hw : w ∈ N.axis (R x₀)) : N.D t w ∈ N.axis (R x₀) := by
  obtain ⟨v, rfl⟩ := N.mem_axis.1 hw
  have key : ∀ y, y = x₀ → ∀ v : TangentSpace (𝓡 (2 * d + 1)) y,
      N.dp y (R y v) ∈ N.axis (R x₀) := by
    intro y hy
    subst hy
    exact fun v => N.mem_axis.2 ⟨v, rfl⟩
  rw [N.D_dp ht, hR]
  exact key _ ht _

/-- A linear symplectic map carries the stable space to the first and the unstable space to the
second axis, and the return map becomes a contraction and an expansion. -/
theorem exists_axes [CompactSpace M] [T2Space M] {T₀ : ℝ} (hT : 0 < T₀)
    (hper : A.flow T₀ x₀ = x₀) :
    ∃ (Θ : (Model d × Model d) ≃L[ℝ] (Model d × Model d)) (S U : Model d →L[ℝ] Model d),
      (∀ v w, stdSymp (Θ v) (Θ w) = stdSymp v w) ∧
      (∀ v, (Θ (N.dp x₀ (A.Ps x₀ v))).2 = 0) ∧ (∀ v, (Θ (N.dp x₀ (A.Pu x₀ v))).1 = 0) ∧
      (∀ v, Θ (N.D T₀ (Θ.symm v)) = (S v.1, U v.2)) ∧
      (∃ n : ℕ, ‖S ^ n‖ < 1) ∧ ∃ (V : Model d →L[ℝ] Model d) (n : ℕ),
        V.comp U = ContinuousLinearMap.id ℝ _ ∧ U.comp V = ContinuousLinearMap.id ℝ _ ∧
          ‖V ^ n‖ < 1 := by
  have hneg : A.flow (-T₀) x₀ = x₀ := by
    conv_lhs => rw [← hper]
    rw [← A.flow.map_add, neg_add_cancel, A.flow.map_zero_apply]
  have hs := N.finrank_axis (A.form_Ps x₀)
  have hu := N.finrank_axis (A.form_Pu x₀)
  rw [A.finrank_range_Ps] at hs
  rw [A.finrank_range_Pu] at hu
  have hdisj : Disjoint (N.axis (A.Ps x₀)) (N.axis (A.Pu x₀)) := by
    refine Submodule.disjoint_def.2 fun w h1 h2 => ?_
    obtain ⟨a, rfl⟩ := N.mem_axis.1 h1
    obtain ⟨b, hb⟩ := N.mem_axis.1 h2
    have h3 : A.Ps x₀ a - A.Pu x₀ b = 0 := by
      refine N.eq_zero_of_dp (by rw [map_sub, hb, sub_self]) ?_
      have h4 : ∀ v w : TangentSpace (𝓡 (2 * d + 1)) x₀,
          A.form.val x₀ ![v - w] = A.form.val x₀ ![v] - A.form.val x₀ ![w] := by
        intro v w
        have h5 := N.form_eq.self_of_nhds
        rw [h5, h5, h5, map_sub, Prod.snd_sub, Prod.snd_sub, Prod.fst_sub, inner_sub_right]
        ring
      rw [h4, A.form_Ps, A.form_Pu, sub_zero]
    have h6 : A.Ps x₀ a = 0 := by
      rw [← A.Ps_idem, sub_eq_zero.1 h3, A.Ps_Pu]
    rw [h6, map_zero]
  have hsup : N.axis (A.Ps x₀) ⊔ N.axis (A.Pu x₀) = ⊤ := by
    refine Submodule.eq_top_of_disjoint _ _ ?_ hdisj
    rw [hs, hu, finrank_prod, finrank_euclideanSpace_fin]
  have hsymp : ∀ v w, stdSymp (N.D T₀ v) (N.D T₀ w) = stdSymp v w :=
    (isSymplecticAtZero_of_primitive (N.contDiffAt_planeFlow hper) (N.contDiffAt_shift hper)
      (N.eventually_shift hper)).self_of_nhds
  obtain ⟨Θ, S, U, h1, h2, h3, h4⟩ := exists_hyperbolic_axes (N.D T₀) (N.D (-T₀))
    (fun v => by rw [← N.D_add hneg hper, neg_add_cancel, N.D_zero])
    (fun v => by rw [← N.D_add hper hneg, add_neg_cancel, N.D_zero]) hsymp
    (N.axis (A.Ps x₀)) (N.axis (A.Pu x₀)) hs hu hsup
    (fun v hv => N.D_mem_axis hper (A.split.Ps_inv T₀ x₀) hv)
    (fun v hv => N.D_mem_axis hper (A.split.Pu_inv T₀ x₀) hv)
    (fun v hv => N.D_mem_axis hneg (A.split.Pu_inv (-T₀) x₀) hv)
    (fun w hw => by
      obtain ⟨v, rfl⟩ := N.mem_axis.1 hw
      simp only [← N.D_nat_mul hper]
      exact N.tendsto_D _ (flow_nat_mul hper) _ ((A.tendsto_nrm_s x₀ v).comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const hT)))
    (fun w hw => by
      obtain ⟨v, rfl⟩ := N.mem_axis.1 hw
      simp only [← N.D_nat_mul hneg]
      refine N.tendsto_D _ (flow_nat_mul hneg) _ ?_
      have h5 : Tendsto (fun n : ℕ => A.split.C * Real.exp (-(A.split.rate * (n * T₀))) *
          A.nrm (A.Pu x₀ v)) atTop (𝓝 0) := by
        have h6 : Tendsto (fun n : ℕ => -(A.split.rate * (n * T₀))) atTop atBot :=
          tendsto_neg_atTop_atBot.comp ((tendsto_natCast_atTop_atTop.atTop_mul_const
            hT).const_mul_atTop A.split.rate_pos)
        simpa using ((Real.tendsto_exp_atBot.comp h6).const_mul A.split.C).mul_const
          (A.nrm (A.Pu x₀ v))
      refine squeeze_zero (fun _ => A.nrm_nonneg _) (fun n => ?_) h5
      have h7 : (n : ℝ) * -T₀ = -(n * T₀) := by ring
      rw [h7]
      exact A.split.contract_u (n * T₀) (by positivity) x₀ v)
  exact ⟨Θ, S, U, h1, fun v => h2 _ (N.mem_axis.2 ⟨v, rfl⟩), fun v => h3 _ (N.mem_axis.2 ⟨v, rfl⟩),
    h4⟩

end StrictChart

end ContactRigidity
