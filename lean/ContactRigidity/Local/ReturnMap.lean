-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Local.ReebChart

/-!
# The return map in a strict Darboux chart

If `φ^t x₀ = x₀`, then `φ^t` is `(w, z) ↦ (f w, z + K w)` near `0` in a strict Darboux chart, where
`w = (q, p)`. The flow keeps the contact form, so `dK = ⟨f₂, df₁⟩ - ⟨w₂, dw₁⟩`. The derivative of
`f` at `0` is the derivative of the flow on the contact plane.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open TauCeti Bundle Metric Set Filter Module

namespace ContactRigidity

universe u

section General

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- The chain rule for a square `F ∘ c = c' ∘ φ`. -/
theorem fderiv_apply_mvfderiv {F : E → E'} {c : M → E} {φ : M → M} {c' : M → E'} {y : M}
    (hF : DifferentiableAt ℝ F (c y)) (hc : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) c y)
    (hφ : MDifferentiableAt (𝓡 n) (𝓡 n) φ y) (hc' : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E') c' (φ y))
    (h : ∀ᶠ z in 𝓝 y, F (c z) = c' (φ z)) (v : TangentSpace (𝓡 n) y) :
    fderiv ℝ F (c y) (mvfderiv (𝓡 n) c y v) =
      mvfderiv (𝓡 n) c' (φ y) (mfderiv (𝓡 n) (𝓡 n) φ y v) := by
  have h1 := hF.hasFDerivAt.hasMFDerivAt.comp y hc.hasMFDerivAt
  have h2 := (hc'.hasMFDerivAt.comp y hφ.hasMFDerivAt).congr_of_eventuallyEq
    (h : (fun z => F (c z)) =ᶠ[𝓝 y] fun z => c' (φ z))
  exact DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) v

/-- The chain rule for `F ∘ c`. -/
theorem mvfderiv_comp_fderiv {F : E → E'} {c : M → E} {y : M}
    (hF : DifferentiableAt ℝ F (c y)) (hc : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) c y)
    (v : TangentSpace (𝓡 n) y) :
    mvfderiv (𝓡 n) (fun z => F (c z)) y v = fderiv ℝ F (c y) (mvfderiv (𝓡 n) c y v) := by
  have h1 := hF.hasFDerivAt.hasMFDerivAt.comp y hc.hasMFDerivAt
  exact DFunLike.congr_fun h1.mfderiv v

end General

namespace StrictChart

variable {d : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model (2 * d + 1)) M]
  [IsManifold (𝓡 (2 * d + 1)) ∞ M] {A : ContactFlow d M} {x₀ : M} (N : StrictChart A x₀)

include N in
theorem χi_zero : N.χi 0 = x₀ := by
  have h1 := N.left_inv.self_of_nhds
  rwa [N.χ_zero] at h1

theorem tendsto_χ : Tendsto N.χ (𝓝 x₀) (𝓝 0) := by
  have h1 := N.contMDiffAt_χ.continuousAt.tendsto
  rwa [N.χ_zero] at h1

theorem tendsto_χi : Tendsto N.χi (𝓝 0) (𝓝 x₀) := by
  have h1 := N.contMDiffAt_χi.continuousAt.tendsto
  rwa [N.χi_zero] at h1

theorem eventually_mdifferentiableAt :
    ∀ᶠ y in 𝓝 x₀, MDifferentiableAt (𝓡 (2 * d + 1)) 𝓘(ℝ, DCoord d) N.χ y := by
  have h1 : ContMDiffAt (𝓡 (2 * d + 1)) 𝓘(ℝ, DCoord d) 1 N.χ x₀ :=
    N.contMDiffAt_χ.of_le (by simp)
  have : IsManifold (𝓡 (2 * d + 1)) 1 M := IsManifold.of_le (n := ∞) (by simp)
  exact ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 h1).mono
    fun y hy => hy.mdifferentiableAt (by simp)

theorem eventually_mdifferentiableAt_symm :
    ∀ᶠ c in 𝓝 0, MDifferentiableAt 𝓘(ℝ, DCoord d) (𝓡 (2 * d + 1)) N.χi c := by
  have h1 : ContMDiffAt 𝓘(ℝ, DCoord d) (𝓡 (2 * d + 1)) 1 N.χi 0 :=
    N.contMDiffAt_χi.of_le (by simp)
  have : IsManifold (𝓡 (2 * d + 1)) 1 M := IsManifold.of_le (n := ∞) (by simp)
  exact ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 h1).mono
    fun y hy => hy.mdifferentiableAt (by simp)

/-- The derivative of the chart is surjective at the points `χi c`. -/
theorem eventually_surjective : ∀ᶠ c in 𝓝 0, ∀ ξ : DCoord d,
    ∃ v : TangentSpace (𝓡 (2 * d + 1)) (N.χi c), mvfderiv (𝓡 (2 * d + 1)) N.χ (N.χi c) v = ξ := by
  filter_upwards [N.eventually_mdifferentiableAt_symm, N.right_inv.eventually_nhds,
    N.tendsto_χi.eventually N.eventually_mdifferentiableAt] with c h1 h2 h3 ξ
  have h4 := (h3.hasMFDerivAt.comp c h1.hasMFDerivAt).congr_of_eventuallyEq
    (h2.mono fun _ h => h.symm : (id : DCoord d → DCoord d) =ᶠ[𝓝 c] _)
  have h5 := hasMFDerivAt_unique h4 (hasMFDerivAt_id c)
  exact ⟨mfderiv 𝓘(ℝ, DCoord d) (𝓡 (2 * d + 1)) N.χi c ξ, DFunLike.congr_fun h5 ξ⟩

theorem surjective : Function.Surjective (mvfderiv (𝓡 (2 * d + 1)) N.χ x₀) := by
  have key : ∀ y, y = x₀ → (∀ ξ : DCoord d, ∃ v : TangentSpace (𝓡 (2 * d + 1)) y,
      mvfderiv (𝓡 (2 * d + 1)) N.χ y v = ξ) →
      Function.Surjective (mvfderiv (𝓡 (2 * d + 1)) N.χ x₀) := by
    rintro y rfl h
    exact h
  exact key _ N.χi_zero N.eventually_surjective.self_of_nhds

theorem injective : Function.Injective (mvfderiv (𝓡 (2 * d + 1)) N.χ x₀) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, DCoord d) (𝓡 (2 * d + 1)) N.χi (N.χ x₀) := by
    rw [N.χ_zero]
    exact N.eventually_mdifferentiableAt_symm.self_of_nhds
  have h2 := (h1.hasMFDerivAt.comp x₀
    N.eventually_mdifferentiableAt.self_of_nhds.hasMFDerivAt).congr_of_eventuallyEq
    (N.left_inv.mono fun _ h => h.symm : id =ᶠ[𝓝 x₀] _)
  have h3 := hasMFDerivAt_unique h2 (hasMFDerivAt_id x₀)
  refine Function.LeftInverse.injective
    (g := fun ξ => mfderiv 𝓘(ℝ, DCoord d) (𝓡 (2 * d + 1)) N.χi (N.χ x₀) ξ) fun v => ?_
  exact DFunLike.congr_fun h3 v

/-- The flow in the chart. -/
noncomputable def chartFlow (t : ℝ) (c : DCoord d) : DCoord d := N.χ (A.flow t (N.χi c))

variable {t s : ℝ}

omit N in
theorem tendsto_flow (ht : A.flow t x₀ = x₀) : Tendsto (A.flow t) (𝓝 x₀) (𝓝 x₀) := by
  have h1 := (A.smooth.contMDiff_apply t).continuous.tendsto x₀
  rwa [ht] at h1

omit N in
theorem mdifferentiable_flow (t : ℝ) :
    MDifferentiable (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) (A.flow t) :=
  (A.smooth.contMDiff_apply t).mdifferentiable (by simp)

theorem chartFlow_zero (ht : A.flow t x₀ = x₀) : N.chartFlow t 0 = 0 := by
  rw [chartFlow, N.χi_zero, ht, N.χ_zero]

theorem contDiffAt_chartFlow (ht : A.flow t x₀ = x₀) : ContDiffAt ℝ ∞ (N.chartFlow t) 0 := by
  have h1 : ContMDiffAt 𝓘(ℝ, DCoord d) (𝓡 (2 * d + 1)) ∞ (fun c => A.flow t (N.χi c)) 0 :=
    ((A.smooth.contMDiff_apply t) _).comp (0 : DCoord d) N.contMDiffAt_χi
  have h2 : ContMDiffAt (𝓡 (2 * d + 1)) 𝓘(ℝ, DCoord d) ∞ N.χ (A.flow t (N.χi 0)) := by
    rw [N.χi_zero, ht]
    exact N.contMDiffAt_χ
  exact (h2.comp (0 : DCoord d) h1).contDiffAt

theorem eventually_chartFlow : ∀ᶠ y in 𝓝 x₀, N.chartFlow t (N.χ y) = N.χ (A.flow t y) := by
  filter_upwards [N.left_inv] with y hy
  rw [chartFlow, hy]

/-- The flow commutes with translation in `z`. -/
theorem eventually_chartFlow_add (ht : A.flow t x₀ = x₀) : ∀ᶠ p : ℝ × DCoord d in 𝓝 (0, 0),
    N.chartFlow t (p.2 + (0, 0, p.1)) = N.chartFlow t p.2 + (0, 0, p.1) := by
  have h1 : Tendsto (fun p : ℝ × DCoord d => p.1) (𝓝 (0, 0)) (𝓝 0) := continuous_fst.tendsto _
  have h2 : Tendsto (fun p : ℝ × DCoord d => p.2) (𝓝 (0, 0)) (𝓝 0) := continuous_snd.tendsto _
  have hi : Tendsto (fun p : ℝ × DCoord d => (p.1, N.χi p.2)) (𝓝 (0, 0)) (𝓝 (0, x₀)) :=
    h1.prodMk_nhds (N.tendsto_χi.comp h2)
  have hi' : Tendsto (fun p : ℝ × DCoord d => (p.1, A.flow t (N.χi p.2))) (𝓝 (0, 0))
      (𝓝 (0, x₀)) := h1.prodMk_nhds (((tendsto_flow ht).comp N.tendsto_χi).comp h2)
  have hf : Tendsto (fun p : ℝ × M => A.flow p.1 p.2) (𝓝 (0, x₀)) (𝓝 x₀) := by
    have h1 := A.smooth.smooth.continuous.tendsto (0, x₀)
    simpa using h1
  filter_upwards [hi.eventually N.flow_eq, hi'.eventually N.flow_eq,
    (hf.comp hi).eventually N.left_inv, h2.eventually N.right_inv] with p h3 h4 h5 h6
  have h7 : N.χi (p.2 + (0, 0, p.1)) = A.flow p.1 (N.χi p.2) := by
    have h8 : N.χ (A.flow p.1 (N.χi p.2)) = p.2 + (0, 0, p.1) := by
      refine h3.trans ?_
      rw [h6]
    rw [← h8]
    exact h5
  rw [chartFlow, h7, ← A.flow.map_add, add_comm t, A.flow.map_add]
  exact h4

/-- The plane part of the flow. -/
noncomputable def planeFlow (t : ℝ) (w : Model d × Model d) : Model d × Model d :=
  plane d (N.chartFlow t (planeIncl d w))

/-- The change of the coordinate `z`. -/
noncomputable def shift (t : ℝ) (w : Model d × Model d) : ℝ :=
  (N.chartFlow t (planeIncl d w)).2.2

theorem planeFlow_zero (ht : A.flow t x₀ = x₀) : N.planeFlow t 0 = 0 := by
  rw [planeFlow, map_zero, N.chartFlow_zero ht, map_zero]

theorem shift_zero (ht : A.flow t x₀ = x₀) : N.shift t 0 = 0 := by
  rw [shift, map_zero, N.chartFlow_zero ht]
  rfl

theorem contDiffAt_planeFlow (ht : A.flow t x₀ = x₀) : ContDiffAt ℝ ∞ (N.planeFlow t) 0 := by
  refine (plane d).contDiff.contDiffAt.comp (0 : Model d × Model d)
    (ContDiffAt.comp (g := N.chartFlow t) (0 : Model d × Model d) ?_
      (planeIncl d).contDiff.contDiffAt)
  rw [map_zero]
  exact N.contDiffAt_chartFlow ht

theorem contDiffAt_shift (ht : A.flow t x₀ = x₀) : ContDiffAt ℝ ∞ (N.shift t) 0 := by
  have h1 : ContDiffAt ℝ ∞ (fun w => N.chartFlow t (planeIncl d w)) 0 := by
    refine ContDiffAt.comp (g := N.chartFlow t) (0 : Model d × Model d) ?_
      (planeIncl d).contDiff.contDiffAt
    rw [map_zero]
    exact N.contDiffAt_chartFlow ht
  exact h1.snd.snd

/-- The return map is `(w, z) ↦ (f w, z + K w)`. -/
theorem eventually_χ_flow (ht : A.flow t x₀ = x₀) : ∀ᶠ y in 𝓝 x₀, N.χ (A.flow t y) =
    planeIncl d (N.planeFlow t (plane d (N.χ y))) +
      (0, 0, (N.χ y).2.2 + N.shift t (plane d (N.χ y))) := by
  have h1 : Tendsto (fun c : DCoord d => (c.2.2, planeIncl d (plane d c))) (𝓝 0) (𝓝 (0, 0)) := by
    have h2 : Continuous fun c : DCoord d => (c.2.2, planeIncl d (plane d c)) := by fun_prop
    have h3 := h2.tendsto 0
    have h4 : (((0 : DCoord d).2.2, planeIncl d (plane d 0)) : ℝ × DCoord d) = (0, 0) := by
      rw [map_zero, map_zero]
      rfl
    rwa [h4] at h3
  filter_upwards [N.eventually_chartFlow (t := t),
    N.tendsto_χ.eventually (h1.eventually (N.eventually_chartFlow_add ht))] with y h2 h3
  have h4 : planeIncl d (plane d (N.χ y)) + (0, 0, (N.χ y).2.2) = N.χ y := by
    simp
  rw [h4, h2] at h3
  rw [h3]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [planeFlow]
  · simp [planeFlow]
  · simp [shift, add_comm]

theorem eventually_plane_χ_flow (ht : A.flow t x₀ = x₀) : ∀ᶠ y in 𝓝 x₀,
    N.planeFlow t (plane d (N.χ y)) = plane d (N.χ (A.flow t y)) := by
  filter_upwards [N.eventually_χ_flow ht] with y hy
  rw [hy]
  simp

/-- The flow keeps the contact form, in the chart. -/
theorem eventually_shift [CompactSpace M] [T2Space M] (ht : A.flow t x₀ = x₀) :
    ∀ᶠ w in 𝓝 0, ∀ δ, fderiv ℝ (N.shift t) w δ =
      inner ℝ (N.planeFlow t w).2 (fderiv ℝ (N.planeFlow t) w δ).1 - inner ℝ w.2 δ.1 := by
  have h1 : ∀ᶠ c in 𝓝 0, ∀ ξ : DCoord d, DifferentiableAt ℝ (N.chartFlow t) c ∧
      (fderiv ℝ (N.chartFlow t) c ξ).2.2 -
        inner ℝ (N.chartFlow t c).2.1 (fderiv ℝ (N.chartFlow t) c ξ).1 =
      ξ.2.2 - inner ℝ c.2.1 ξ.1 := by
    have h2 : ∀ᶠ c in 𝓝 0, DifferentiableAt ℝ (N.chartFlow t) c :=
      (((N.contDiffAt_chartFlow ht).of_le (m := 1) (by simp)).eventually (by simp)).mono
        fun c hc => hc.differentiableAt (by simp)
    have hf := (tendsto_flow ht).comp N.tendsto_χi
    filter_upwards [h2, N.eventually_surjective, N.right_inv, N.tendsto_χi.eventually N.form_eq,
      hf.eventually N.form_eq, N.tendsto_χi.eventually N.eventually_mdifferentiableAt,
      hf.eventually N.eventually_mdifferentiableAt,
      N.tendsto_χi.eventually (N.eventually_chartFlow (t := t)).eventually_nhds]
      with c h3 h4 h5 h6 h7 h8 h9 h10 ξ
    obtain ⟨v, rfl⟩ := h4 ξ
    refine ⟨h3, ?_⟩
    have h11 := fderiv_apply_mvfderiv (by rwa [h5]) h8 (mdifferentiable_flow t _) h9 h10 v
    rw [h5] at h11
    have h12 := h7 (mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) (A.flow t) (N.χi c) v)
    have h13 := A.form_mfderiv_flow t (N.χi c) v
    have h14 := h6 v
    rw [h5] at h14
    rw [h11, ← h14, ← h13]
    exact h12.symm
  have h2 : Tendsto (planeIncl d) (𝓝 0) (𝓝 0) := by
    have h3 := (planeIncl d).continuous.tendsto 0
    rwa [map_zero] at h3
  filter_upwards [h2.eventually h1] with w hw δ
  have h4 := (hw 0).1.hasFDerivAt.comp w (planeIncl d).hasFDerivAt
  have h5 : HasFDerivAt (N.planeFlow t) _ w := (plane d).hasFDerivAt.comp w h4
  have h6 : HasFDerivAt (N.shift t) _ w := h4.snd.snd
  have h7 := (hw (planeIncl d δ)).2
  rw [h5.fderiv, h6.fderiv]
  have h8 : (planeIncl d δ).2.2 = 0 := rfl
  have h9 : (planeIncl d δ).1 = δ.1 := rfl
  have h10 : (planeIncl d w).2.1 = w.2 := rfl
  rw [h8, h9, h10, zero_sub] at h7
  have h11 : ∀ a b c : ℝ, a - b = -c → a = b - c := fun a b c h => by linarith
  exact h11 _ _ _ h7

end StrictChart

end ContactRigidity
