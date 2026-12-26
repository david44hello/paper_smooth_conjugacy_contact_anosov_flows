-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Defs.Plaques
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Measure
public import TauCeti.Geometry.Contact.Volume

/-!
# Periodic points are dense

The Reeb flow keeps the volume of the contact form. The volume is finite and positive on open sets,
so almost every point is recurrent, and the closing lemma gives periodic points.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open TauCeti Bundle Metric Set Filter Module MeasureTheory

namespace ContactRigidity

universe u

namespace ContactFlow

variable {d : ℕ} {M : Type u} [MetricSpace M] [CompactSpace M] [ChartedSpace (Model (2 * d + 1)) M]
  [IsManifold (𝓡 (2 * d + 1)) ∞ M] (A : ContactFlow d M)

theorem mpullback_form (t : ℝ) :
    mpullback (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) (A.flow t) A.form.val = A.form.val := by
  have h1 : (A.isContact.reebFlow A.isContact.isCompleteVectorField_reebVectorField).toFun t =
    A.flow.toFun t := funext (A.flow_eq_reebFlow t)
  funext x
  have h2 := A.isContact.mpullback_reebFlow_apply
    A.isContact.isCompleteVectorField_reebVectorField t x
  rwa [h1] at h2

theorem mpullback_dform (t : ℝ) :
    mpullback (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) (A.flow t)
      (mextDerivₗ (𝓡 (2 * d + 1)) 1 A.form).val = (mextDerivₗ (𝓡 (2 * d + 1)) 1 A.form).val := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h1 : v = ![v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [h1, mpullback_apply_pair, mextDerivₗ_apply]
  exact A.dform_mfderiv_flow t x (v 0) (v 1)

theorem mpullback_wedgePow (t : ℝ) (m : ℕ) :
    mpullback (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) (A.flow t)
      ((mextDerivₗ (𝓡 (2 * d + 1)) 1 A.form).wedgePow m).val =
        ((mextDerivₗ (𝓡 (2 * d + 1)) 1 A.form).wedgePow m).val := by
  induction m with
  | zero =>
    rw [SmoothForm.wedgePow_zero, mpullback_ofFunction]
    rfl
  | succ m ih =>
    have h1 : ((mextDerivₗ (𝓡 (2 * d + 1)) 1 A.form).wedgePow (m + 1)).val =
        RoughForm.wedge ((mextDerivₗ (𝓡 (2 * d + 1)) 1 A.form).wedgePow m).val
          (mextDerivₗ (𝓡 (2 * d + 1)) 1 A.form).val := by
      rw [SmoothForm.wedgePow_succ, SmoothForm.coe_wedge]
    rw [h1, mpullback_wedge, ih, A.mpullback_dform]

/-- The contact volume form `α ∧ (dα)^d`. -/
noncomputable def volForm : SmoothForm (𝓡 (2 * d + 1)) M ℝ (1 + 2 * d) :=
  SmoothForm.wedge A.form ((mextDerivₗ (𝓡 (2 * d + 1)) 1 A.form).wedgePow d)

theorem mpullback_volForm (t : ℝ) :
    mpullback (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) (A.flow t) A.volForm.val = A.volForm.val := by
  rw [volForm, SmoothForm.coe_wedge, mpullback_wedge, A.mpullback_form, A.mpullback_wedgePow]

/-- Points that return close to themselves after a time of at least one are dense. -/
theorem exists_return (x : M) {ε : ℝ} (hε : 0 < ε) :
    ∃ (y : M) (T : ℝ), dist x y < ε ∧ 1 ≤ T ∧ dist (A.flow T y) y < 2 * ε := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have : Fact (finrank ℝ (Model (2 * d + 1)) = 1 + 2 * d) :=
    ⟨by rw [finrank_euclideanSpace_fin]; ring⟩
  let μ : Measure M := RoughForm.measure A.volForm.val
  have hsm : IsSmoothForm (𝓡 (2 * d + 1)) 0 A.volForm.val :=
    A.volForm.isSmoothForm.of_le (m := 0) (by simp)
  have : IsLocallyFiniteMeasure μ := RoughForm.isLocallyFiniteMeasure_measure hsm
  have : IsFiniteMeasure μ := ⟨isCompact_univ.measure_lt_top⟩
  have : μ.IsOpenPosMeasure := RoughForm.isOpenPosMeasure_measure hsm
    ((SmoothForm.isContactForm_iff_wedge_wedgePow_apply_ne_zero
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2 * d + 1)) A.form).1 A.isContact)
  have hmp : MeasurePreserving (A.flow 1) μ μ := by
    have h1 := (A.flow.toHomeomorph 1).measurePreserving_measure_mpullback
      (((A.smooth.contMDiff_apply 1).mdifferentiable (by simp)) :
        MDifferentiable (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) (A.flow.toHomeomorph 1)) A.volForm.val
    have h2 : mpullback (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) (A.flow.toHomeomorph 1) A.volForm.val =
      A.volForm.val := A.mpullback_volForm 1
    rw [h2] at h1
    exact h1
  obtain ⟨y, hy, m, hm, hm2⟩ := hmp.conservative.exists_mem_iterate_mem
    (s := ball x ε) measurableSet_ball.nullMeasurableSet
    (isOpen_ball.measure_ne_zero μ ⟨x, mem_ball_self hε⟩)
  refine ⟨y, m, by rw [dist_comm]; exact hy, by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm, ?_⟩
  have h3 : ∀ m : ℕ, (A.flow 1)^[m] y = A.flow m y := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, ← A.flow.map_add]
      congr 1
      push_cast
      ring
  rw [h3] at hm2
  have h4 := dist_triangle_right (A.flow m y) y x
  rw [mem_ball] at hm2 hy
  linarith

/-- **Density of the periodic points.** -/
theorem exists_periodic (hCL : ClosingLemma.{u}) (x : M) {ε : ℝ} (hε : 0 < ε) :
    ∃ (y : M) (T : ℝ), 0 < T ∧ A.flow T y = y ∧ dist x y < ε := by
  obtain ⟨δ, hδ, h1⟩ := hCL (2 * d + 1) M A.form.reebVectorField A.flow A.smooth ⟨A.split⟩ (ε / 2)
    (by positivity)
  obtain ⟨y, T, h2, h3, h4⟩ := A.exists_return x (ε := min (ε / 2) (δ / 2)) (by positivity)
  obtain ⟨z, T', h5, h6, h7⟩ := h1 y T h3 (h4.trans_le (by
    have := min_le_right (ε / 2) (δ / 2); linarith))
  refine ⟨z, T', h5, h6, ?_⟩
  have h8 := dist_triangle x y z
  have h9 := h2.trans_le (min_le_left _ _)
  linarith

end ContactFlow

end ContactRigidity
