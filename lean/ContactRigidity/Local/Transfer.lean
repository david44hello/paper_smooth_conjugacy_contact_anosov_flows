-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Local.AsymClose
public import ContactRigidity.Local.ModelLemmas

/-!
# Transfer of links through a conjugacy

A conjugacy with the same time carries stable sets to stable sets and unstable sets to unstable
sets. So a link between an unstable and a stable plaque near a periodic point becomes a link with
the same time near the image point. -/

@[expose] public section

open scoped Manifold ContDiff Topology
open TauCeti Bundle Metric Set Filter

namespace ContactRigidity

universe u

namespace NormalCoord

section Axis

variable {d : ℕ} {M : Type u} [MetricSpace M] [ChartedSpace (Model (2 * d + 1)) M]
  [IsManifold (𝓡 (2 * d + 1)) ∞ M] {A : ContactFlow d M} {x₀ : M} {T₀ : ℝ} {ℓ : ℕ}
  {P : LocalModel (Fin d)} (N : NormalCoord A x₀ T₀ ℓ P)

/-- Points whose forward orbit stays close to the periodic orbit and is asymptotic to it lie on the
axis `z = 0`, `u = 0`. -/
theorem exists_stable_axis (hT : 0 < T₀) (hper : A.flow T₀ x₀ = x₀) : ∃ ε > 0, ∀ y,
    AsymClose A.flow ε x₀ y → (N.Ψ y).1 = 0 ∧ (N.Ψ y).2.2 = 0 := by
  obtain ⟨r₀, hr₀, h1, -⟩ := P.exists_axis_radius
  have h2 : ∀ᶠ y in 𝓝 x₀, ‖(N.Ψ y).2‖ ≤ r₀ := by
    have h3 : Tendsto (fun y => ‖(N.Ψ y).2‖) (𝓝 x₀) (𝓝 0) := by
      have h4 := (continuous_snd.norm.tendsto (0 : Coord d)).comp N.tendsto_Ψ
      rwa [show ‖(0 : Coord d).2‖ = 0 by simp] at h4
    exact (h3.eventually_lt_const hr₀).mono fun _ h => h.le
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h2.and N.step)
  have hperj : ∀ j : ℕ, A.flow (j * T₀) x₀ = x₀ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show ((j + 1 : ℕ) : ℝ) * T₀ = T₀ + j * T₀ by push_cast; ring, A.flow.map_add, ih, hper]
  refine ⟨ε / 2, by positivity, fun y hy => ?_⟩
  have h4 : ∀ j : ℕ, A.flow (j * T₀) y ∈ ball x₀ ε := fun j => by
    have h5 := hy.1 (j * T₀) (by positivity)
    rw [hperj, dist_comm] at h5
    exact mem_ball.2 (by linarith)
  have h5 := h1 (fun j => N.Ψ (A.flow (j * T₀) y)) (fun j => by
      have h6 := (h3 _ (h4 j)).2
      rwa [← A.flow.map_add, show T₀ + j * T₀ = ((j + 1 : ℕ) : ℝ) * T₀ by push_cast; ring] at h6)
    (fun j => (h3 _ (h4 j)).1) (N.tendsto_Ψ.comp (by
      have h6 : Tendsto (fun j : ℕ => (j : ℝ) * T₀) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const hT
      have h7 := hy.2.comp h6
      rw [tendsto_iff_dist_tendsto_zero]
      refine h7.congr fun j => ?_
      rw [Function.comp_apply, hperj, dist_comm]))
  simpa using h5

/-- The same for backward orbits and the axis `z = 0`, `s = 0`. -/
theorem exists_unstable_axis (hT : 0 < T₀) (hper : A.flow T₀ x₀ = x₀) : ∃ ε > 0, ∀ y,
    AsymClose A.flow.reverse ε x₀ y → (N.Ψ y).1 = 0 ∧ (N.Ψ y).2.1 = 0 := by
  obtain ⟨r₀, hr₀, -, h1⟩ := P.exists_axis_radius
  have h2 : ∀ᶠ y in 𝓝 x₀, ‖(N.Ψ y).2‖ ≤ r₀ := by
    have h3 : Tendsto (fun y => ‖(N.Ψ y).2‖) (𝓝 x₀) (𝓝 0) := by
      have h4 := (continuous_snd.norm.tendsto (0 : Coord d)).comp N.tendsto_Ψ
      rwa [show ‖(0 : Coord d).2‖ = 0 by simp] at h4
    exact (h3.eventually_lt_const hr₀).mono fun _ h => h.le
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h2.and N.step)
  have hper' : A.flow (-T₀) x₀ = x₀ := by
    nth_rewrite 1 [← hper]
    rw [← A.flow.map_add]
    simp
  have hperj : ∀ j : ℕ, A.flow (-(j * T₀)) x₀ = x₀ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show -(((j + 1 : ℕ) : ℝ) * T₀) = -T₀ + -(j * T₀) by push_cast; ring, A.flow.map_add, ih,
        hper']
  refine ⟨ε / 2, by positivity, fun y hy => ?_⟩
  have h4 : ∀ j : ℕ, A.flow (-(j * T₀)) y ∈ ball x₀ ε := fun j => by
    have h5 := hy.1 (j * T₀) (by positivity)
    rw [Flow.reverse_apply, Flow.reverse_apply, hperj, dist_comm] at h5
    exact mem_ball.2 (by linarith)
  have h5 := h1 (fun j => N.Ψ (A.flow (-(j * T₀)) y)) (fun j => by
      have h6 := (h3 _ (h4 (j + 1))).2
      rwa [← A.flow.map_add,
        show T₀ + -(((j + 1 : ℕ) : ℝ) * T₀) = -((j : ℝ) * T₀) by push_cast; ring] at h6)
    (fun j => (h3 _ (h4 j)).1) (N.tendsto_Ψ.comp (by
      have h6 : Tendsto (fun j : ℕ => (j : ℝ) * T₀) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const hT
      have h7 := hy.2.comp h6
      rw [tendsto_iff_dist_tendsto_zero]
      refine h7.congr fun j => ?_
      rw [Function.comp_apply, Flow.reverse_apply, Flow.reverse_apply, hperj, dist_comm]))
  simpa using h5

/-- The points with coordinates `(0, v)`. -/
def slice (v : (Fin d → ℝ) × (Fin d → ℝ)) : M := N.Φ (0, v)

theorem tendsto_slice : Tendsto N.slice (𝓝 0) (𝓝 x₀) :=
  N.tendsto_Φ.comp ((Continuous.prodMk continuous_const continuous_id).tendsto' _ _ rfl)

theorem eventually_Ψ_slice : ∀ᶠ v in 𝓝 0, N.Ψ (N.slice v) = (0, v) :=
  (show Tendsto (fun v : (Fin d → ℝ) × (Fin d → ℝ) => ((0 : ℝ), v)) (𝓝 0) (𝓝 0) from
    (Continuous.prodMk continuous_const continuous_id).tendsto' _ _ rfl).eventually N.right_inv

theorem tendsto_flow_slice : Tendsto
    (fun p : ℝ × ((Fin d → ℝ) × (Fin d → ℝ)) => A.flow p.1 (N.slice p.2)) (𝓝 0) (𝓝 x₀) := by
  have h1 : Tendsto (fun p : ℝ × ((Fin d → ℝ) × (Fin d → ℝ)) => (p.1, N.slice p.2)) (𝓝 0)
      (𝓝 (0, x₀)) :=
    (continuous_fst.tendsto' _ _ rfl).prodMk_nhds
      (N.tendsto_slice.comp (continuous_snd.tendsto' _ _ rfl))
  have h2 : Tendsto (fun p : ℝ × M => A.flow p.1 p.2) (𝓝 (0, x₀)) (𝓝 (A.flow 0 x₀)) :=
    (A.flow.continuous continuous_fst continuous_snd).tendsto (0, x₀)
  rw [A.flow.map_zero_apply] at h2
  exact h2.comp h1

/-- The coordinate `z` is the time along the flow. -/
theorem eventually_flow_slice : ∀ᶠ p : ℝ × ((Fin d → ℝ) × (Fin d → ℝ)) in 𝓝 0,
    N.Ψ (A.flow p.1 (N.slice p.2)) = p ∧ N.Φ p = A.flow p.1 (N.slice p.2) := by
  have h1 : Tendsto (fun p : ℝ × ((Fin d → ℝ) × (Fin d → ℝ)) => (p.1, N.slice p.2)) (𝓝 0)
      (𝓝 (0, x₀)) :=
    (continuous_fst.tendsto' _ _ rfl).prodMk_nhds
      (N.tendsto_slice.comp (continuous_snd.tendsto' _ _ rfl))
  filter_upwards [h1.eventually N.flow_eq, N.tendsto_flow_slice.eventually N.left_inv,
    (continuous_snd.tendsto' (0 : ℝ × ((Fin d → ℝ) × (Fin d → ℝ))) 0 rfl).eventually
      N.eventually_Ψ_slice] with p h2 h3 h4
  have h5 : N.Ψ (A.flow p.1 (N.slice p.2)) = p := by
    rw [h2, h4]
    simp
  rw [h5] at h3
  exact ⟨h5, h3⟩

/-- In a small ball a step of the model is a return of the flow, up to the change of `z`. -/
theorem exists_step_flow (hper : A.flow T₀ x₀ = x₀) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ (a b : Coord d), P.Step a b → ‖a.2‖ ≤ r → ‖b.2‖ ≤ r → |b.1 - a.1| ≤ η ∧
      A.flow T₀ (N.slice a.2) = A.flow (b.1 - a.1) (N.slice b.2) := by
  obtain ⟨r₁, hr₁, h1⟩ := P.exists_step_unique
  have h2 : Tendsto (fun v => A.flow T₀ (N.slice v)) (𝓝 0) (𝓝 x₀) := by
    have h3 := ((A.flow.continuous_toFun T₀).tendsto x₀).comp N.tendsto_slice
    rwa [hper] at h3
  have h3 : ∀ᶠ v in 𝓝 0, ‖(N.Ψ (A.flow T₀ (N.slice v))).2‖ < r₁ := by
    have h4 := (continuous_snd.norm.tendsto (0 : Coord d)).comp (N.tendsto_Ψ.comp h2)
    rw [show ‖(0 : Coord d).2‖ = 0 by simp] at h4
    exact h4.eventually_lt_const hr₁
  obtain ⟨r₂, hr₂, h4⟩ := Metric.eventually_nhds_iff_ball.1 (N.eventually_Ψ_slice.and
    ((N.tendsto_slice.eventually N.step).and ((h2.eventually N.left_inv).and h3)))
  obtain ⟨r₃, hr₃, h5⟩ := Metric.eventually_nhds_iff_ball.1 N.eventually_flow_slice
  obtain ⟨r₄, hr₄, h6⟩ := P.exists_drift (ε := min η (r₃ / 2)) (by positivity)
  refine ⟨min (min (r₁ / 2) (r₂ / 2)) (min (r₃ / 2) r₄), by positivity, fun a b hab ha hb => ?_⟩
  have ha1 : ‖a.2‖ < r₁ := by
    have := ha.trans ((min_le_left _ _).trans (min_le_left _ _)); linarith
  have hb1 : ‖b.2‖ < r₁ := by
    have := hb.trans ((min_le_left _ _).trans (min_le_left _ _)); linarith
  have ha2 : ‖a.2‖ < r₂ := by
    have := ha.trans ((min_le_left _ _).trans (min_le_right _ _)); linarith
  have hb3 : ‖b.2‖ < r₃ := by
    have := hb.trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have h7 := h6 a b hab (ha.trans ((min_le_right _ _).trans (min_le_right _ _)))
    (hb.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨h7.trans (min_le_left _ _), ?_⟩
  obtain ⟨h8, h9, h10, h11⟩ := h4 a.2 (mem_ball_zero_iff.2 ha2)
  rw [h8] at h9
  have h12 : P.Step (0, a.2) (b.1 - a.1, b.2) := by
    have h13 := hab.add_fst (-a.1)
    rwa [neg_add_cancel, neg_add_eq_sub] at h13
  have h13 := h1 _ _ _ h9 h12 ha1 h11 hb1
  have h14 : ((b.1 - a.1, b.2) : Coord d) ∈ ball 0 r₃ := by
    rw [mem_ball_zero_iff, Prod.norm_def]
    have := h7.trans (min_le_right _ _)
    exact max_lt (by rw [Real.norm_eq_abs]; linarith) hb3
  have h15 := (h5 _ h14).2
  rw [← h10, h13, h15]

end Axis

end NormalCoord

theorem PotentialGerm.continuousAt_grad {ι : Type} [Fintype ι] {m : ℕ} (F : PotentialGerm ι m) :
    ContinuousAt F.grad 0 := by
  obtain ⟨K, hK⟩ := F.grad_lipschitz
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun y : ι → ℝ => (y, (0 : ι → ℝ))) (𝓝 0) (𝓝 0) :=
    (Continuous.prodMk continuous_id continuous_const).tendsto' _ _ rfl
  have h2 : Tendsto (fun y : ι → ℝ => K * ‖y - 0‖) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (h1.eventually hK) h2

theorem PotentialGerm.continuousAt_val {ι : Type} [Fintype ι] {m : ℕ} (F : PotentialGerm ι m) :
    ContinuousAt F.val 0 := F.hasGrad.self_of_nhds.continuousAt

section Transfer

variable {d : ℕ} {M : Type u} [MetricSpace M] [CompactSpace M] [ChartedSpace (Model (2 * d + 1)) M]
  [IsManifold (𝓡 (2 * d + 1)) ∞ M] {A : ContactFlow d M} {x₀ : M} {T₀ : ℝ} {ℓ : ℕ}
  {P : LocalModel (Fin d)} (N : NormalCoord A x₀ T₀ ℓ P)
  {M' : Type u} [MetricSpace M'] [ChartedSpace (Model (2 * d + 1)) M']
  [IsManifold (𝓡 (2 * d + 1)) ∞ M'] {B : ContactFlow d M'} {ℓ' : ℕ} {P' : LocalModel (Fin d)}

/-- **Transfer of links.** -/
theorem exists_transfer {h : M → M'} (hh : Continuous h)
    (hconj : ∀ t x, h (A.flow t x) = B.flow t (h x)) (hper : A.flow T₀ x₀ = x₀)
    (N' : NormalCoord B (h x₀) T₀ ℓ' P') {r' : ℝ} (hr' : 0 < r') :
    ∃ r > 0, ∀ (y y₁ : M) (m m' : ℕ) (F G : PotentialGerm (Fin d) m)
      (F' G' : PotentialGerm (Fin d) m'),
      N.UnstableGraph y F → N.StableGraph y₁ G → N'.UnstableGraph (h y) F' →
      N'.StableGraph (h y₁) G' →
      N.Ψ y = (0, (N.Ψ y).2.1, 0) → N.Φ (N.Ψ y) = y → ContinuousAt N.Φ (N.Ψ y) →
      ContinuousAt N'.Ψ (h y) → (N'.Ψ (h y)).2.2 = 0 →
      N.Ψ y₁ = (0, 0, (N.Ψ y₁).2.2) → N.Φ (N.Ψ y₁) = y₁ → ContinuousAt N.Φ (N.Ψ y₁) →
      ContinuousAt N'.Ψ (h y₁) → (N'.Ψ (h y₁)).2.1 = 0 →
      ∀ ρ' > 0, ∃ ρ > 0, ∀ k τ, Linked P r F G ρ k τ → Linked P' r' F' G' ρ' k τ := by
  -- the radii
  have hT0 : Tendsto (fun v => h (N.slice v)) (𝓝 0) (𝓝 (h x₀)) :=
    (hh.tendsto x₀).comp N.tendsto_slice
  have e1 : ∀ᶠ p : ℝ × ((Fin d → ℝ) × (Fin d → ℝ)) in 𝓝 0,
      N'.Ψ (B.flow p.1 (h (N.slice p.2))) =
        (p.1 + (N'.Ψ (h (N.slice p.2))).1, (N'.Ψ (h (N.slice p.2))).2) := by
    have h1 : Tendsto (fun p : ℝ × ((Fin d → ℝ) × (Fin d → ℝ)) => (p.1, h (N.slice p.2))) (𝓝 0)
        (𝓝 (0, h x₀)) :=
      (continuous_fst.tendsto' _ _ rfl).prodMk_nhds
        (hT0.comp (continuous_snd.tendsto' _ _ rfl))
    exact h1.eventually N'.flow_eq
  have e2 : ∀ᶠ v in 𝓝 0, P'.Step (N'.Ψ (h (N.slice v))) (N'.Ψ (B.flow T₀ (h (N.slice v)))) ∧
      ‖(N'.Ψ (h (N.slice v))).2‖ < r' := by
    refine (hT0.eventually N'.step).and ?_
    have h4 := (continuous_snd.norm.tendsto (0 : Coord d)).comp (N'.tendsto_Ψ.comp hT0)
    rw [show ‖(0 : Coord d).2‖ = 0 by simp] at h4
    exact h4.eventually_lt_const hr'
  obtain ⟨η, hη, h1⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and N.eventually_flow_slice)
  obtain ⟨r₂, hr₂, h2⟩ := Metric.eventually_nhds_iff_ball.1 e2
  obtain ⟨r₃, hr₃, h3⟩ := N.exists_step_flow hper (η := η / 2) (by positivity)
  refine ⟨min (min (η / 2) (r₂ / 2)) r₃, by positivity, ?_⟩
  intro y y₁ m m' F G F' G' hF hG hF' hG' hy hy2 hy3 hy4 hy5 hq hq2 hq3 hq4 hq5 ρ' hρ'
  have hbox : ∀ {z : ℝ} {v : (Fin d → ℝ) × (Fin d → ℝ)}, |z| ≤ η / 2 →
      ‖v‖ ≤ min (min (η / 2) (r₂ / 2)) r₃ → ((z, v) : Coord d) ∈ ball 0 η := fun hz hv => by
    rw [mem_ball_zero_iff, Prod.norm_def]
    have := hv.trans ((min_le_left _ _).trans (min_le_left _ _))
    exact max_lt (by rw [Real.norm_eq_abs]; linarith) (by linarith)
  -- the starting points
  have s0 : Tendsto (fun u => (u ⬝ᵥ F.grad u - F.val u, F.grad u, u)) (𝓝 0) (𝓝 (N.Ψ y)) := by
    have h4 : ContinuousAt (fun u : Fin d → ℝ => (u ⬝ᵥ F.grad u - F.val u, F.grad u, u)) 0 := by
      refine ContinuousAt.prodMk (ContinuousAt.sub ?_ F.continuousAt_val)
        (F.continuousAt_grad.prodMk continuousAt_id)
      simp only [dotProduct]
      exact tendsto_finsetSum _ fun i _ => ((continuous_apply i).continuousAt.mul
        ((continuous_apply i).continuousAt.comp F.continuousAt_grad))
    have h5 := h4.tendsto
    rw [zero_dotProduct, F.val_zero, sub_zero, hF.grad_zero, ← hy] at h5
    exact h5
  have t0 : Tendsto (fun s => (G.val s, s, G.grad s)) (𝓝 0) (𝓝 (N.Ψ y₁)) := by
    have h5 := (G.continuousAt_val.prodMk (continuousAt_id.prodMk G.continuousAt_grad)).tendsto
    rw [G.val_zero, id, hG.grad_zero, ← hq] at h5
    exact h5
  have s1 : Tendsto (fun u => N'.Ψ (h (N.Φ (u ⬝ᵥ F.grad u - F.val u, F.grad u, u)))) (𝓝 0)
      (𝓝 (N'.Ψ (h y))) := by
    have h4 := hy3.tendsto.comp s0
    rw [hy2] at h4
    exact hy4.tendsto.comp ((hh.tendsto y).comp h4)
  have t1 : Tendsto (fun s => N'.Ψ (h (N.Φ (G.val s, s, G.grad s)))) (𝓝 0) (𝓝 (N'.Ψ (h y₁))) := by
    have h4 := hq3.tendsto.comp t0
    rw [hq2] at h4
    exact hq4.tendsto.comp ((hh.tendsto y₁).comp h4)
  obtain ⟨ε, hε, gF⟩ := hF'.graph
  obtain ⟨ε', hε', gG⟩ := hG'.graph
  obtain ⟨δ, hδ, mF⟩ := exists_asymClose_map (φ := A.flow.reverse) (φ' := B.flow.reverse) hh
    (reverse_conj hconj) hε
  obtain ⟨δ', hδ', mG⟩ := exists_asymClose_map hh hconj hε'
  have s2 : ∀ᶠ u in 𝓝 (0 : Fin d → ℝ), AsymClose A.flow.reverse δ y
        (N.Φ (u ⬝ᵥ F.grad u - F.val u, F.grad u, u)) ∧ |u ⬝ᵥ F.grad u - F.val u| < η / 2 ∧
      ‖(N'.Ψ (h (N.Φ (u ⬝ᵥ F.grad u - F.val u, F.grad u, u)))).2.2‖ < ρ' := by
    refine (hF.mem δ hδ).and (Eventually.and ?_ ?_)
    · have h4 := (continuous_fst.abs.tendsto (N.Ψ y)).comp s0
      rw [show |(N.Ψ y).1| = 0 by rw [hy]; simp] at h4
      exact h4.eventually_lt_const (by positivity)
    · have h4 := (continuous_snd.snd.norm.tendsto (N'.Ψ (h y))).comp s1
      rw [hy5, norm_zero] at h4
      exact h4.eventually_lt_const hρ'
  have t2 : ∀ᶠ s in 𝓝 (0 : Fin d → ℝ), AsymClose A.flow δ' y₁ (N.Φ (G.val s, s, G.grad s)) ∧
      |G.val s| < η / 2 ∧ ‖(N'.Ψ (h (N.Φ (G.val s, s, G.grad s)))).2.1‖ < ρ' := by
    refine (hG.mem δ' hδ').and (Eventually.and ?_ ?_)
    · have h4 := (continuous_fst.abs.tendsto (N.Ψ y₁)).comp t0
      rw [show |(N.Ψ y₁).1| = 0 by rw [hq]; simp] at h4
      exact h4.eventually_lt_const (by positivity)
    · have h4 := (continuous_snd.fst.norm.tendsto (N'.Ψ (h y₁))).comp t1
      rw [hq5, norm_zero] at h4
      exact h4.eventually_lt_const hρ'
  obtain ⟨ρ₁, hρ₁, s3⟩ := Metric.eventually_nhds_iff_ball.1 s2
  obtain ⟨ρ₂, hρ₂, t3⟩ := Metric.eventually_nhds_iff_ball.1 t2
  refine ⟨min (ρ₁ / 2) (ρ₂ / 2), by positivity, ?_⟩
  rintro k τ ⟨c, c1, c2, c3, c4, c5, c6, c7, c8⟩
  -- the image chain
  have key : ∀ {z : ℝ} {v : (Fin d → ℝ) × (Fin d → ℝ)}, |z| ≤ η / 2 →
      ‖v‖ ≤ min (min (η / 2) (r₂ / 2)) r₃ →
      N'.Ψ (h (N.Φ (z, v))) = (z + (N'.Ψ (h (N.slice v))).1, (N'.Ψ (h (N.slice v))).2) := by
    intro z v hz hv
    obtain ⟨k1, -, k2⟩ := h1 _ (hbox hz hv)
    rw [k2, hconj]
    exact k1
  refine ⟨fun j => ((c j).1 + (N'.Ψ (h (N.slice (c j).2))).1, (N'.Ψ (h (N.slice (c j).2))).2),
    fun j hj => ?_, fun j hj => ?_, ?_⟩
  · have a1 := c2 j hj.le
    have a2 := c2 (j + 1) hj
    obtain ⟨a3, a4⟩ := h3 _ _ (c1 j hj) (a1.trans (min_le_right _ _)) (a2.trans (min_le_right _ _))
    have a5 := (h2 (c j).2 (mem_ball_zero_iff.2 (by
      have := a1.trans ((min_le_left _ _).trans (min_le_right _ _)); linarith))).1
    rw [← hconj, a4, hconj, (h1 _ (hbox a3 a2)).1] at a5
    have a6 := a5.add_fst (c j).1
    convert a6 using 2
    ring
  · have a1 := c2 j hj
    exact (h2 (c j).2 (mem_ball_zero_iff.2 (by
      have := a1.trans ((min_le_left _ _).trans (min_le_right _ _)); linarith))).2.le
  · have u1 : (c 0).2.2 ∈ ball (0 : Fin d → ℝ) ρ₁ := mem_ball_zero_iff.2 (by
      have := c3.trans (min_le_left _ _); linarith)
    have v1 : (c k).2.1 ∈ ball (0 : Fin d → ℝ) ρ₂ := mem_ball_zero_iff.2 (by
      have := c6.trans (min_le_right _ _); linarith)
    obtain ⟨u2, u3, u4⟩ := s3 _ u1
    obtain ⟨v2, v3, v4⟩ := t3 _ v1
    have hc0 : (((c 0).2.2 ⬝ᵥ F.grad (c 0).2.2 - F.val (c 0).2.2, F.grad (c 0).2.2, (c 0).2.2) :
        Coord d) = ((c 0).1, (c 0).2) := by
      rw [← c4, ← c5]
    have hck : ((G.val (c k).2.1, (c k).2.1, G.grad (c k).2.1) : Coord d) =
        ((c k).1 + τ, (c k).2) := by
      rw [← c7, ← c8]
    have hz0 : |(c 0).1| ≤ η / 2 := by
      have := u3.le
      rwa [← c4, ← c5] at this
    have hzk : |(c k).1 + τ| ≤ η / 2 := by
      rw [c8]
      exact v3.le
    rw [hc0] at u2 u4
    rw [hck] at v2 v4
    have w1 := gF _ (mF _ _ u2)
    have w2 := gG _ (mG _ _ v2)
    rw [key hz0 (c2 0 (Nat.zero_le _))] at w1 u4
    rw [key hzk (c2 k le_rfl)] at w2 v4
    refine ⟨u4.le, w1.1, w1.2, v4.le, w2.1, ?_⟩
    have w3 := w2.2
    simp only at w3 ⊢
    rw [← w3]
    ring

end Transfer

end ContactRigidity
