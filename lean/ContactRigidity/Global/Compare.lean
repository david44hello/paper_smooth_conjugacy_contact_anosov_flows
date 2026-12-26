-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Defs.Plaques
public import ContactRigidity.Analysis.BddDeriv

/-!
# Lengths and the flow in charts

Near the centre of a chart the length of a tangent vector is comparable to the norm of its image in
the chart. The flow in charts is jointly smooth, and its derivative grows at most exponentially.
-/

@[expose] public section

open scoped Manifold ContDiff Topology Nat
open TauCeti Bundle Metric Set Filter

namespace ContactRigidity

universe u

namespace ContactFlow

variable {d : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model (2 * d + 1)) M]
  [IsManifold (𝓡 (2 * d + 1)) ∞ M] (A : ContactFlow d M)

/-- The derivative of the chart at `a`. -/
noncomputable def dch (a : M) {x : M} (v : TangentSpace (𝓡 (2 * d + 1)) x) : Model (2 * d + 1) :=
  mvfderiv (𝓡 (2 * d + 1)) (extChartAt (𝓡 (2 * d + 1)) a) x v

theorem exists_compare (a : M) : ∃ C, 1 ≤ C ∧ ∀ᶠ x in 𝓝 a, ∀ v : TangentSpace (𝓡 (2 * d + 1)) x,
    ‖dch a v‖ ≤ C * A.nrm v ∧ A.nrm v ≤ C * ‖dch a v‖ := by
  let : RiemannianBundle (fun x : M => TangentSpace (𝓡 (2 * d + 1)) x) :=
    ⟨A.split.metric.toRiemannianMetric⟩
  have hn : ∀ (x : M) (v : TangentSpace (𝓡 (2 * d + 1)) x), ‖v‖ = A.nrm v := fun x v => by
    rw [norm_eq_sqrt_real_inner]
    rfl
  obtain ⟨C₁, hC₁, h1⟩ := eventually_norm_trivializationAt_lt (Model (2 * d + 1))
    (fun x : M => TangentSpace (𝓡 (2 * d + 1)) x) a
  obtain ⟨C₂, hC₂, h2⟩ := eventually_norm_symmL_trivializationAt_lt (Model (2 * d + 1))
    (fun x : M => TangentSpace (𝓡 (2 * d + 1)) x) a
  refine ⟨max 1 (max C₁ C₂), le_max_left _ _, ?_⟩
  filter_upwards [h1, h2, chart_source_mem_nhds (Model (2 * d + 1)) a] with x h3 h4 hx v
  have hb : x ∈ (trivializationAt (Model (2 * d + 1))
      (fun x : M => TangentSpace (𝓡 (2 * d + 1)) x) a).baseSet := by
    simpa using hx
  have h5 : (trivializationAt (Model (2 * d + 1))
      (fun x : M => TangentSpace (𝓡 (2 * d + 1)) x) a).continuousLinearMapAt ℝ x v = dch a v := by
    rw [TangentBundle.continuousLinearMapAt_trivializationAt hx]
    rfl
  constructor
  · rw [← h5, ← hn]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    exact mul_le_mul_of_nonneg_right (h3.le.trans ((le_max_left _ _).trans (le_max_right _ _)))
      (norm_nonneg _)
  · have h6 := Bundle.Trivialization.symmL_continuousLinearMapAt (R := ℝ) (trivializationAt
      (Model (2 * d + 1)) (fun x : M => TangentSpace (𝓡 (2 * d + 1)) x) a) hb v
    rw [h5] at h6
    rw [← hn]
    nth_rewrite 1 [← h6]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    exact mul_le_mul_of_nonneg_right (h4.le.trans ((le_max_right _ _).trans (le_max_right _ _)))
      (norm_nonneg _)

/-- The flow from the chart at `a` to the chart at `b`. -/
noncomputable def flowChart (a b : M) (p : ℝ × Model (2 * d + 1)) : Model (2 * d + 1) :=
  extChartAt (𝓡 (2 * d + 1)) b (A.flow p.1 ((extChartAt (𝓡 (2 * d + 1)) a).symm p.2))

theorem contDiffAt_flowChart {a b x : M} {t : ℝ} (hx : x ∈ (extChartAt (𝓡 (2 * d + 1)) a).source)
    (hy : A.flow t x ∈ (extChartAt (𝓡 (2 * d + 1)) b).source) (k : ℕ) :
    ContDiffAt ℝ k (A.flowChart a b) (t, extChartAt (𝓡 (2 * d + 1)) a x) := by
  have h1 : ContMDiffAt 𝓘(ℝ, Model (2 * d + 1)) (𝓡 (2 * d + 1)) ∞
      (extChartAt (𝓡 (2 * d + 1)) a).symm (extChartAt (𝓡 (2 * d + 1)) a x) :=
    (contMDiffOn_extChartAt_symm a).contMDiffAt
      ((isOpen_extChartAt_target a).mem_nhds ((extChartAt (𝓡 (2 * d + 1)) a).map_source hx))
  have h2 : ContMDiffAt 𝓘(ℝ, ℝ × Model (2 * d + 1)) (𝓘(ℝ, ℝ).prod (𝓡 (2 * d + 1))) ∞
      (fun p : ℝ × Model (2 * d + 1) => (p.1, (extChartAt (𝓡 (2 * d + 1)) a).symm p.2))
      (t, extChartAt (𝓡 (2 * d + 1)) a x) := by
    refine ContMDiffAt.prodMk contDiff_fst.contMDiff.contMDiffAt ?_
    exact ContMDiffAt.comp (t, extChartAt (𝓡 (2 * d + 1)) a x) h1
      contDiff_snd.contMDiff.contMDiffAt
  have h3 : ContMDiffAt 𝓘(ℝ, ℝ × Model (2 * d + 1)) (𝓡 (2 * d + 1)) ∞
      (fun p : ℝ × Model (2 * d + 1) => A.flow p.1 ((extChartAt (𝓡 (2 * d + 1)) a).symm p.2))
      (t, extChartAt (𝓡 (2 * d + 1)) a x) :=
    ContMDiffAt.comp (t, extChartAt (𝓡 (2 * d + 1)) a x) A.smooth.smooth.contMDiffAt h2
  have h4 : ContMDiffAt (𝓡 (2 * d + 1)) 𝓘(ℝ, Model (2 * d + 1)) ∞ (extChartAt (𝓡 (2 * d + 1)) b)
      (A.flow t ((extChartAt (𝓡 (2 * d + 1)) a).symm (extChartAt (𝓡 (2 * d + 1)) a x))) := by
    rw [(extChartAt (𝓡 (2 * d + 1)) a).left_inv hx]
    exact contMDiffAt_extChartAt' (by simpa using hy)
  exact (ContMDiffAt.comp (t, extChartAt (𝓡 (2 * d + 1)) a x) h4 h3).contDiffAt.of_le
    (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))

/-- The derivative of the flow in charts. -/
theorem fderiv_flowChart {a b x : M} {t : ℝ} (hx : x ∈ (extChartAt (𝓡 (2 * d + 1)) a).source)
    (hy : A.flow t x ∈ (extChartAt (𝓡 (2 * d + 1)) b).source)
    (v : TangentSpace (𝓡 (2 * d + 1)) x) :
    fderiv ℝ (fun m => A.flowChart a b (t, m)) (extChartAt (𝓡 (2 * d + 1)) a x) (dch a v) =
      dch b (mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) (A.flow t) x v) := by
  have h1 : MDifferentiableAt (𝓡 (2 * d + 1)) 𝓘(ℝ, Model (2 * d + 1))
      (extChartAt (𝓡 (2 * d + 1)) a) x := mdifferentiableAt_extChartAt (by simpa using hx)
  have h2 : MDifferentiableAt (𝓡 (2 * d + 1)) 𝓘(ℝ, Model (2 * d + 1))
      (extChartAt (𝓡 (2 * d + 1)) b) (A.flow t x) :=
          mdifferentiableAt_extChartAt (by simpa using hy)
  have h3 : MDifferentiableAt (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) (A.flow t) x :=
    (A.smooth.contMDiff_apply t).mdifferentiable (by simp) x
  have h4 : DifferentiableAt ℝ (fun m => A.flowChart a b (t, m))
      (extChartAt (𝓡 (2 * d + 1)) a x) := by
    have h5 := (A.contDiffAt_flowChart hx hy 1).differentiableAt (by simp)
    exact h5.comp _ ((differentiableAt_const t).prodMk differentiableAt_id)
  have h5 := h4.hasFDerivAt.hasMFDerivAt.comp x h1.hasMFDerivAt
  have h6 := h2.hasMFDerivAt.comp x h3.hasMFDerivAt
  have h7 : (fun m => A.flowChart a b (t, m)) ∘ extChartAt (𝓡 (2 * d + 1)) a =ᶠ[𝓝 x]
      extChartAt (𝓡 (2 * d + 1)) b ∘ A.flow t := by
    filter_upwards [(isOpen_extChartAt_source a).mem_nhds hx] with z hz
    simp only [Function.comp_apply, flowChart]
    rw [(extChartAt (𝓡 (2 * d + 1)) a).left_inv hz]
  have h8 := hasMFDerivAt_unique (h5.congr_of_eventuallyEq h7.symm) h6
  exact DFunLike.congr_fun h8 v

variable [CompactSpace M]

/-- The derivative of the flow grows at most exponentially. -/
theorem exists_growth : ∃ C Λ : ℝ, 1 ≤ C ∧ 0 ≤ Λ ∧ ∀ (t : ℝ), 0 ≤ t → ∀ (x : M)
    (v : TangentSpace (𝓡 (2 * d + 1)) x),
    A.nrm (mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) (A.flow t) x v) ≤
      C * Real.exp (Λ * t) * A.nrm v := by
  obtain ⟨-, -, C, hC, h1⟩ := exists_uniform_const (X := ℝ × M) (K := Icc 0 1 ×ˢ univ)
    (isCompact_Icc.prod isCompact_univ)
    (P := fun p _ C => ∀ v : TangentSpace (𝓡 (2 * d + 1)) p.2,
      A.nrm (mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) (A.flow p.1) p.2 v) ≤ C * A.nrm v)
    (fun p _ _ C C' _ hCC h v => (h v).trans
      (mul_le_mul_of_nonneg_right hCC (A.nrm_nonneg v))) (by
      rintro ⟨t, x⟩ -
      refine ⟨1, one_pos, ?_⟩
      obtain ⟨C₁, hC₁, h1⟩ := A.exists_compare x
      obtain ⟨C₂, hC₂, h2⟩ := A.exists_compare (A.flow t x)
      have hx : x ∈ (extChartAt (𝓡 (2 * d + 1)) x).source := mem_extChartAt_source x
      have hy : A.flow t x ∈ (extChartAt (𝓡 (2 * d + 1)) (A.flow t x)).source :=
        mem_extChartAt_source _
      obtain ⟨δ, hδ, C₃, hC₃, h3⟩ := exists_bddDeriv_partial (A.contDiffAt_flowChart hx hy 1)
      refine ⟨C₂ * (C₃ * C₁), ?_⟩
      have hcont : Tendsto (fun p : ℝ × M => A.flow p.1 p.2) (𝓝 (t, x)) (𝓝 (A.flow t x)) :=
        (A.flow.continuous continuous_fst continuous_snd).tendsto (t, x)
      have h4 : ∀ᶠ p : ℝ × M in 𝓝 (t, x), p.1 ∈ ball t δ :=
        (continuous_fst.tendsto (t, x)).eventually (ball_mem_nhds t hδ)
      have h5 : ∀ᶠ p : ℝ × M in 𝓝 (t, x), extChartAt (𝓡 (2 * d + 1)) x p.2 ∈
          ball (extChartAt (𝓡 (2 * d + 1)) x x) δ :=
        ((continuousAt_extChartAt x).tendsto.comp (continuous_snd.tendsto (t, x))).eventually
          (ball_mem_nhds _ hδ)
      refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      filter_upwards [(continuous_snd.tendsto (t, x)).eventually h1, hcont.eventually h2, h4, h5,
        (continuous_snd.tendsto (t, x)).eventually ((isOpen_extChartAt_source x).mem_nhds hx),
        hcont.eventually ((isOpen_extChartAt_source (A.flow t x)).mem_nhds hy)]
        with p g1 g2 g3 g4 g5 g6 v
      refine (g2 _).2.trans ?_
      rw [← A.fderiv_flowChart g5 g6 v, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      have g7 := (h3 p.1 g3 _ g4).2 1 le_rfl
      rw [norm_iteratedFDeriv_one] at g7
      rw [mul_assoc]
      exact mul_le_mul g7 (g1 v).1 (norm_nonneg _) (by linarith))
  have hstep : ∀ (n : ℕ) (x : M) (v : TangentSpace (𝓡 (2 * d + 1)) x) (r : ℝ), 0 ≤ r → r ≤ 1 →
      A.nrm (mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) (A.flow (n + r)) x v) ≤
        C ^ (n + 1) * A.nrm v := by
    intro n
    induction n with
    | zero =>
      intro x v r hr hr1
      have h2 := h1 (r, x) ⟨⟨hr, hr1⟩, mem_univ _⟩ v
      have h3 : ((0 : ℕ) : ℝ) + r = r := by simp
      rw [h3, zero_add, pow_one]
      exact h2
    | succ n ih =>
      intro x v r hr hr1
      have h2 : A.flow (((n + 1 : ℕ) : ℝ) + r) = A.flow 1 ∘ A.flow (n + r) := by
        funext z
        rw [Function.comp_apply, ← A.flow.map_add]
        congr 1
        push_cast
        ring
      have h3 : ∀ s, MDifferentiable (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) (A.flow s) := fun s =>
        (A.smooth.contMDiff_apply s).mdifferentiable (by simp)
      have h4 : ∀ ψ : M → M, ψ = A.flow 1 ∘ A.flow (n + r) →
          A.nrm (mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) ψ x v) ≤ C ^ (n + 1 + 1) * A.nrm v := by
        rintro _ rfl
        rw [mfderiv_comp x (h3 1 _) (h3 _ x)]
        have h5 := h1 (1, A.flow (n + r) x) ⟨⟨zero_le_one, le_rfl⟩, mem_univ _⟩
          (mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) (A.flow (n + r)) x v)
        refine h5.trans ?_
        rw [pow_succ' C (n + 1), mul_assoc]
        exact mul_le_mul_of_nonneg_left (ih x v r hr hr1) (by linarith)
      exact h4 _ h2
  refine ⟨C, Real.log C, hC, Real.log_nonneg hC, fun t ht x v => ?_⟩
  have h2 := hstep ⌊t⌋₊ x v (t - ⌊t⌋₊) (sub_nonneg.2 (Nat.floor_le ht))
    (by linarith [Nat.lt_floor_add_one t])
  rw [add_sub_cancel] at h2
  refine h2.trans (mul_le_mul_of_nonneg_right ?_ (A.nrm_nonneg v))
  have hC0 : 0 < C := by linarith
  rw [pow_succ', ← Real.rpow_natCast, Real.rpow_def_of_pos hC0]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0.le
  exact mul_le_mul_of_nonneg_left (Nat.floor_le ht) (Real.log_nonneg hC)

end ContactFlow

end ContactRigidity
