-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Global.FoliationChart
public import ContactRigidity.Global.LeafSmooth

/-!
# Uniform bounds along the plaques in the chart

A conjugacy with the same time that has uniformly bounded derivatives along the strong plaques has
them also along the weak plaques, because along the flow it is given by the flow of the target.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open TauCeti Bundle Metric Set Filter

namespace ContactRigidity

universe u

section Calculus

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem BddDeriv.prodMk {k : ℕ} {C C' : ℝ} {f : E → F} {g : E → G} {s : Set E}
    (hf : BddDeriv k C f s) (hg : BddDeriv k C' g s) :
    BddDeriv k (max C C') (fun x => (f x, g x)) s := by
  intro x hx
  refine ⟨(hf x hx).1.prodMk (hg x hx).1, fun i hi => ?_⟩
  rw [iteratedFDeriv_prodMk (hf x hx).1 (hg x hx).1 (by exact_mod_cast hi),
    ContinuousMultilinearMap.opNorm_prod]
  exact max_le_max ((hf x hx).2 i hi) ((hg x hx).2 i hi)

theorem BddDeriv.clm_comp {k : ℕ} {C : ℝ} {f : E → F} {s : Set E} (hf : BddDeriv k C f s)
    (L : F →L[ℝ] G) : BddDeriv k (‖L‖ * C) (fun x => L (f x)) s := by
  intro x hx
  refine ⟨L.contDiff.contDiffAt.comp x (hf x hx).1, fun i hi => ?_⟩
  exact (L.norm_iteratedFDeriv_comp_left (hf x hx).1 (by exact_mod_cast hi)).trans
    (mul_le_mul_of_nonneg_left ((hf x hx).2 i hi) (norm_nonneg _))

/-- A smooth map has bounded derivatives on a compact set. -/
theorem exists_bddDeriv_of_isCompact {K : Set E} (hK : IsCompact K) {f : E → G}
    (hf : ∀ x ∈ K, ∀ k : ℕ, ContDiffAt ℝ k f x) (k : ℕ) : ∃ C, 1 ≤ C ∧ BddDeriv k C f K := by
  obtain ⟨-, -, C, hC, h1⟩ := exists_uniform_const hK
    (P := fun x _ C => BddDeriv k C f {x}) (fun x _ _ C C' _ hCC h => h.mono hCC subset_rfl)
    (fun x hx => by
      obtain ⟨δ, hδ, C, -, h1⟩ := exists_bddDeriv (hf x hx k)
      refine ⟨1, one_pos, C, nhdsWithin_le_nhds ?_⟩
      filter_upwards [ball_mem_nhds x hδ] with y hy
      exact h1.mono le_rfl (singleton_subset_iff.2 hy))
  exact ⟨C, hC, fun x hx => h1 x hx x rfl⟩

/-- A linear isomorphism that maps the unit ball into a small ball. -/
theorem exists_small_equiv [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (h : Module.finrank ℝ E = Module.finrank ℝ F) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ L : E ≃L[ℝ] F, ∀ τ ∈ ball (0 : E) 1, ‖L τ‖ < ρ := by
  let L₀ : E ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq h
  have hN : 0 < ‖(L₀ : E →L[ℝ] F)‖ + 1 := by positivity
  have hc : ρ / (‖(L₀ : E →L[ℝ] F)‖ + 1) ≠ 0 := by positivity
  refine ⟨(L₀.toLinearEquiv.trans (LinearEquiv.smulOfNeZero ℝ F _ hc)).toContinuousLinearEquiv,
    fun τ hτ => ?_⟩
  change ‖(ρ / (‖(L₀ : E →L[ℝ] F)‖ + 1)) • L₀ τ‖ < ρ
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_iff₀ hN]
  refine mul_lt_mul_of_pos_left ?_ hρ
  rw [mem_ball_zero_iff] at hτ
  have h1 : ‖L₀ τ‖ ≤ ‖(L₀ : E →L[ℝ] F)‖ * ‖τ‖ := (L₀ : E →L[ℝ] F).le_opNorm τ
  nlinarith [norm_nonneg (L₀ : E →L[ℝ] F), norm_nonneg τ]

omit [NormedSpace ℝ E] in
/-- A property that holds near `(p, 0)` holds on a product of an open set and a ball. -/
theorem exists_open_radius {X : Type*} [TopologicalSpace X] {p : X} {Q : X × E → Prop}
    (h : ∀ᶠ q in 𝓝 (p, (0 : E)), Q q) : ∃ W : Set X, IsOpen W ∧ p ∈ W ∧ ∃ ρ > 0,
      ∀ x ∈ W, ∀ v : E, ‖v‖ < ρ → Q (x, v) := by
  rw [nhds_prod_eq] at h
  obtain ⟨p₁, hp₁, p₂, hp₂, h5⟩ := Filter.eventually_prod_iff.1 h
  obtain ⟨ρ, hρ, h6⟩ := Metric.eventually_nhds_iff_ball.1 hp₂
  obtain ⟨W, hW, hWo, hpW⟩ := mem_nhds_iff.1 hp₁
  exact ⟨W, hWo, hpW, ρ, hρ, fun x hx v hv => h5 (hW hx) (h6 v (mem_ball_zero_iff.2 hv))⟩

end Calculus

namespace ContactFlow

variable {d : ℕ} {M M' : Type u} [MetricSpace M] [ChartedSpace (Model (2 * d + 1)) M]
  [IsManifold (𝓡 (2 * d + 1)) ∞ M] [MetricSpace M'] [ChartedSpace (Model (2 * d + 1)) M']
  [IsManifold (𝓡 (2 * d + 1)) ∞ M']

/-- The flow in the chart at `b` is smooth near `(0, b)`. -/
theorem eventually_contDiffAt_flowChart (B : ContactFlow d M') (b : M') :
    ∀ᶠ q : ℝ × Model (2 * d + 1) in 𝓝 (0, extChartAt (𝓡 (2 * d + 1)) b b),
      ∀ k : ℕ, ContDiffAt ℝ k (B.flowChart b b) q := by
  have h1 : ∀ᶠ q : ℝ × Model (2 * d + 1) in 𝓝 (0, extChartAt (𝓡 (2 * d + 1)) b b),
      q.2 ∈ (extChartAt (𝓡 (2 * d + 1)) b).target :=
    (continuous_snd.tendsto (0, extChartAt (𝓡 (2 * d + 1)) b b)).eventually
      (extChartAt_target_mem_nhds (I := 𝓡 (2 * d + 1)) b)
  have h2 : ContinuousAt (fun q : ℝ × Model (2 * d + 1) =>
      B.flow q.1 ((extChartAt (𝓡 (2 * d + 1)) b).symm q.2))
      (0, extChartAt (𝓡 (2 * d + 1)) b b) := by
    have h3 : ContinuousAt (fun q : ℝ × Model (2 * d + 1) =>
        (q.1, (extChartAt (𝓡 (2 * d + 1)) b).symm q.2)) (0, extChartAt (𝓡 (2 * d + 1)) b b) :=
      continuousAt_fst.prodMk (ContinuousAt.comp (g := (extChartAt (𝓡 (2 * d + 1)) b).symm)
        (f := Prod.snd) (continuousAt_extChartAt_symm b) continuousAt_snd)
    exact (B.flow.continuous continuous_fst continuous_snd).continuousAt.comp h3
  have h4 := h2.tendsto
  simp only [extChartAt_to_inv, B.flow.map_zero_apply] at h4
  filter_upwards [h1, h4.eventually (extChartAt_source_mem_nhds (I := 𝓡 (2 * d + 1)) b)] with q h5
      h6 k
  have h7 := B.contDiffAt_flowChart ((extChartAt (𝓡 (2 * d + 1)) b).map_target h5) h6 k
  rwa [(extChartAt (𝓡 (2 * d + 1)) b).right_inv h5] at h7

/-- The map `h` in the charts at `p` and at `h p`. -/
noncomputable def mapChart (h : M → M') (p : M) (y : Model (2 * d + 1)) : Model (2 * d + 1) :=
  extChartAt (𝓡 (2 * d + 1)) (h p) (h ((extChartAt (𝓡 (2 * d + 1)) p).symm y))

variable {h : M → M'} {p : M} {W : Set M} {r : ℝ}

omit [IsManifold (𝓡 (2 * d + 1)) ∞ M] [IsManifold (𝓡 (2 * d + 1)) ∞ M'] in
/-- Bounds along the strong plaques in linear parameters. -/
theorem exists_bddDeriv_strong {φ : Flow ℝ M}
    {R : (x : M) → TangentSpace (𝓡 (2 * d + 1)) x →L[ℝ] TangentSpace (𝓡 (2 * d + 1)) x}
    (D : PlaqueData φ R p d) (hWU : W ⊆ D.U) (hr1 : r ≤ 1)
    (hbd : ∀ m : ℕ, ∃ C, ∀ x ∈ W,
      BddDeriv m C (fun s => extChartAt (𝓡 (2 * d + 1)) (h p) (h (D.e x s))) (ball 0 r))
    (L : Model d ≃L[ℝ] Model d) (hL : ∀ τ ∈ ball (0 : Model d) 1, ‖L τ‖ < r) (m : ℕ) :
    ∃ C, ∀ y ∈ centres p W, BddDeriv m C
      (fun τ => mapChart h p (D.c ((extChartAt (𝓡 (2 * d + 1)) p).symm y) (L τ))) (ball 0 1) := by
  obtain ⟨C₂, h2⟩ := hbd m
  obtain ⟨C₃, hC₃, h3⟩ := exists_bddDeriv_of_isCompact (isCompact_closedBall (0 : Model d) 1)
    (f := L) (fun _ _ _ => L.contDiff.contDiffAt) m
  refine ⟨m.factorial * max C₂ 0 * C₃ ^ m, fun y hy => ?_⟩
  refine (BddDeriv.comp isOpen_ball isOpen_ball ((h2 _ hy.2).mono (le_max_left _ 0) subset_rfl)
    (h3.mono le_rfl ball_subset_closedBall) hC₃ (le_max_right _ _)
    fun τ hτ => mem_ball_zero_iff.2 (hL τ hτ)).congr isOpen_ball fun τ hτ => ?_
  rw [mapChart, ← D.e_eq (hWU hy.2) (mem_ball_zero_iff.2 ((hL τ hτ).trans_le hr1))]
  rfl

/-- Bounds along the weak plaques. -/
theorem exists_bddDeriv_weak {A : ContactFlow d M} {B : ContactFlow d M'}
    (hconj : ∀ t x, h (A.flow t x) = B.flow t (h x)) (D : PlaqueData A.flow A.Ps p d)
    (hWU : W ⊆ D.U) (hr1 : r ≤ 1)
    (hsrc' : ∀ x ∈ W, ∀ s ∈ ball (0 : Model d) r,
      h (D.e x s) ∈ (extChartAt (𝓡 (2 * d + 1)) (h p)).source)
    (hbd : ∀ m : ℕ, ∃ C, ∀ x ∈ W,
      BddDeriv m C (fun s => extChartAt (𝓡 (2 * d + 1)) (h p) (h (D.e x s))) (ball 0 r))
    {δ : ℝ} (hδ : ∀ q ∈ closedBall ((0 : ℝ), extChartAt (𝓡 (2 * d + 1)) (h p) (h p)) δ,
      ∀ k : ℕ, ContDiffAt ℝ k (B.flowChart (h p) (h p)) q)
    (L : Model (d + 1) ≃L[ℝ] ℝ × Model d) (hL : ∀ τ ∈ ball (0 : Model (d + 1)) 1, ‖L τ‖ < r)
    (hsrc : ∀ x ∈ W, ∀ τ ∈ ball (0 : Model (d + 1)) 1,
      A.flow (L τ).1 (D.e x (L τ).2) ∈ (extChartAt (𝓡 (2 * d + 1)) p).source)
    (hLδ : ∀ x ∈ W, ∀ τ ∈ ball (0 : Model (d + 1)) 1,
      ((L τ).1, extChartAt (𝓡 (2 * d + 1)) (h p) (h (D.e x (L τ).2))) ∈
        ball ((0 : ℝ), extChartAt (𝓡 (2 * d + 1)) (h p) (h p)) δ) (m : ℕ) :
    ∃ C, ∀ y ∈ centres p W, BddDeriv m C
      (fun τ => mapChart h p (weak D ((extChartAt (𝓡 (2 * d + 1)) p).symm y) (L τ)))
      (ball 0 1) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_bddDeriv_of_isCompact (isCompact_closedBall _ _) hδ m
  obtain ⟨C₂, h2⟩ := hbd m
  obtain ⟨C₃, hC₃, h3⟩ := exists_bddDeriv_of_isCompact
    (isCompact_closedBall (0 : Model (d + 1)) 1) (f := fun τ => (L τ).2)
    (fun _ _ _ => (contDiff_snd.comp L.contDiff).contDiffAt) m
  obtain ⟨C₄, hC₄, h4⟩ := exists_bddDeriv_of_isCompact
    (isCompact_closedBall (0 : Model (d + 1)) 1) (f := fun τ => (L τ).1)
    (fun _ _ _ => (contDiff_fst.comp L.contDiff).contDiffAt) m
  have hL2 : ∀ τ ∈ ball (0 : Model (d + 1)) 1, (L τ).2 ∈ ball (0 : Model d) r := fun τ hτ =>
    mem_ball_zero_iff.2 ((norm_snd_le _).trans_lt (hL τ hτ))
  refine ⟨m.factorial * C₁ * (max C₄ (m.factorial * max C₂ 0 * C₃ ^ m)) ^ m, fun y hy => ?_⟩
  set x := (extChartAt (𝓡 (2 * d + 1)) p).symm y with hx
  have hxU : x ∈ D.U := hWU hy.2
  have h5 := BddDeriv.comp isOpen_ball isOpen_ball
    ((h2 x hy.2).mono (le_max_left _ 0) subset_rfl)
    (h3.mono le_rfl ball_subset_closedBall) hC₃ (le_max_right _ _) hL2
  have h6 := (h4.mono le_rfl ball_subset_closedBall).prodMk h5
  refine (BddDeriv.comp isOpen_ball isOpen_ball (h1.mono le_rfl ball_subset_closedBall) h6
    (hC₄.trans (le_max_left _ _)) (by linarith) (hLδ x hy.2)).congr isOpen_ball fun τ hτ => ?_
  have h7 : (L τ).2 ∈ ball (0 : Model d) 1 := ball_subset_ball hr1 (hL2 τ hτ)
  simp only [Function.comp_apply, flowChart]
  rw [mapChart, weak_eq D hxU h7, (extChartAt (𝓡 (2 * d + 1)) p).left_inv (hsrc x hy.2 τ hτ), hconj,
    (extChartAt (𝓡 (2 * d + 1)) (h p)).left_inv (hsrc' x hy.2 _ (hL2 τ hτ))]

end ContactFlow

end ContactRigidity
