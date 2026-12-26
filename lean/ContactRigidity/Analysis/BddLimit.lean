-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Analysis.BddDeriv
public import ContactRigidity.Analysis.UniformBound

/-!
# Limits of maps with bounded derivatives
-/

@[expose] public section

open Metric Set Filter Topology

namespace ContactRigidity

/-- A pointwise limit of maps with bounded derivatives through order `m + 2` has the same bounds
through order `m`. -/
theorem bddDeriv_of_tendsto {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {U : Set E}
    (hU : IsOpen U) {m : ℕ} {C : ℝ} {f : ℕ → E → F} {g : E → F}
    (hf : ∀ n, BddDeriv (m + 2) C (f n) U)
    (hlim : ∀ s ∈ U, Tendsto (fun n => f n s) atTop (𝓝 (g s))) : BddDeriv m C g U := by
  have hdiff : ∀ n i, i < m + 2 → ∀ s ∈ U, HasFDerivAt (iteratedFDeriv ℝ i (f n))
      (fderiv ℝ (iteratedFDeriv ℝ i (f n)) s) s := fun n i hi s hs =>
    ((hf n s hs).1.differentiableAt_iteratedFDeriv (by exact_mod_cast hi)).hasFDerivAt
  have hone : ∀ i ≤ m, (∀ s ∈ U, Tendsto (fun n => iteratedFDeriv ℝ i (f n) s) atTop
      (𝓝 (iteratedFDeriv ℝ i g s))) → ∀ s ∈ U, ∃ g', HasFDerivAt (iteratedFDeriv ℝ i g) g' s ∧
        Tendsto (fun n => fderiv ℝ (iteratedFDeriv ℝ i (f n)) s) atTop (𝓝 g') := by
    intro i him hi s hs
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU s hs
    have hC2 : 0 ≤ C := (norm_nonneg _).trans ((hf 0 s hs).2 0 (Nat.zero_le _))
    refine hasFDerivAt_of_tendsto_of_lipschitz (r := r) (L := C) hr hC2
      (f' := fun n y => fderiv ℝ (iteratedFDeriv ℝ i (f n)) y)
      (fun n y hy => hdiff n i (by omega) y (hrU hy)) (fun n y hy => ?_) (fun y hy => hi y (hrU hy))
    have h1 : ‖iteratedFDeriv ℝ (i + 1) (f n) y - iteratedFDeriv ℝ (i + 1) (f n) s‖ ≤
        C * ‖y - s‖ :=
      (convex_ball s r).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z hz => (hdiff n (i + 1) (by omega) z (hrU hz)).hasFDerivWithinAt)
        (fun z hz => by rw [norm_fderiv_iteratedFDeriv]; exact (hf n z (hrU hz)).2 _ (by omega))
        (mem_ball_self hr) hy
    rw [fderiv_iteratedFDeriv, Function.comp_apply, Function.comp_apply]
    have h2 := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => E) F).dist_map
      (iteratedFDeriv ℝ (i + 1) (f n) y) (iteratedFDeriv ℝ (i + 1) (f n) s)
    rw [dist_eq_norm, dist_eq_norm] at h2
    exact h2.le.trans h1
  have key : ∀ i ≤ m, (∀ s ∈ U, Tendsto (fun n => iteratedFDeriv ℝ i (f n) s) atTop
      (𝓝 (iteratedFDeriv ℝ i g s))) ∧ ∀ s ∈ U, DifferentiableAt ℝ (iteratedFDeriv ℝ i g) s := by
    intro i
    induction i with
    | zero =>
      intro him
      have h0 : ∀ s ∈ U, Tendsto (fun n => iteratedFDeriv ℝ 0 (f n) s) atTop
          (𝓝 (iteratedFDeriv ℝ 0 g s)) := fun s hs => by
        simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
        exact ((continuousMultilinearCurryFin0 ℝ E F).symm.continuous.tendsto _).comp (hlim s hs)
      exact ⟨h0, fun s hs => let ⟨_, h1, _⟩ := hone 0 him h0 s hs; h1.differentiableAt⟩
    | succ i ih =>
      intro him
      have h0 : ∀ s ∈ U, Tendsto (fun n => iteratedFDeriv ℝ (i + 1) (f n) s) atTop
          (𝓝 (iteratedFDeriv ℝ (i + 1) g s)) := fun s hs => by
        obtain ⟨g', h1, h2⟩ := hone i (by omega) (ih (by omega)).1 s hs
        simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
        rw [h1.fderiv]
        exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => E)
          F).symm.continuous.tendsto _).comp h2
      exact ⟨h0, fun s hs => let ⟨_, h1, _⟩ := hone (i + 1) him h0 s hs; h1.differentiableAt⟩
  have hsm : ContDiffOn ℝ m g U := by
    refine contDiffOn_of_differentiableOn (n := m) fun j hj => ?_
    exact DifferentiableOn.congr
      (fun s hs => ((key j (by exact_mod_cast hj)).2 s hs).differentiableWithinAt)
      fun s hs => iteratedFDerivWithin_of_isOpen j hU hs
  exact fun s hs => ⟨hsm.contDiffAt (hU.mem_nhds hs), fun i hi =>
    le_of_tendsto' ((key i hi).1 s hs).norm fun n => (hf n s hs).2 i (by omega)⟩

end ContactRigidity
