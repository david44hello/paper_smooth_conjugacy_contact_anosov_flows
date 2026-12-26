-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Local.NormalFormProof
public import ContactRigidity.Local.InvariantAxes
public import ContactRigidity.Local.LiftChart

/-!
# Normal coordinates at a periodic point: the proof

In a strict Darboux chart the return map is `(w, z) ↦ (f w, z + K w)` with a hyperbolic symplectic
germ `f`. A linear symplectic map carries the stable and the unstable space to the axes, the normal
form conjugates the germ to a balanced model, and a primitive lifts the conjugacy to the contact
chart.
-/

@[expose] public section

open scoped Manifold ContDiff Topology NNReal
open TauCeti Bundle Metric Set Filter MvPolynomial

namespace ContactRigidity

universe u

namespace StrictChart

variable {d : ℕ} {M : Type u} [MetricSpace M] [ChartedSpace (Model (2 * d + 1)) M]
  [IsManifold (𝓡 (2 * d + 1)) ∞ M] {A : ContactFlow d M} {x₀ : M} (N : StrictChart A x₀)

theorem tendsto_plane_χ : Tendsto (fun y => plane d (N.χ y)) (𝓝 x₀) (𝓝 0) := by
  have h1 := ((plane d).continuous.tendsto 0).comp N.tendsto_χ
  rwa [map_zero] at h1

/-- A symplectic conjugacy of the plane part of the return map to a balanced model gives normal
coordinates. -/
theorem nonempty_normalCoord [CompactSpace M] {T₀ : ℝ} (hper : A.flow T₀ x₀ = x₀) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (P : LocalModel (Fin d)) {g : Model d × Model d → Model d × Model d}
    (hg0 : g 0 = 0) (hg : ContDiffAt ℝ (ℓ + 2 : ℕ) g 0) (hs : IsSymplecticAtZero g)
    (hstep : ∀ᶠ w in 𝓝 0, P.PlaneStep (g w) (g (N.planeFlow T₀ w)))
    (hPs : ∀ v, (fderiv ℝ g 0 (N.dp x₀ (A.Ps x₀ v))).2 = 0)
    (hPu : ∀ v, (fderiv ℝ g 0 (N.dp x₀ (A.Pu x₀ v))).1 = 0) :
    Nonempty (NormalCoord A x₀ T₀ ℓ P) := by
  have hℓ0 : (ℓ : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
  have hℓ2 : (ℓ : WithTop ℕ∞) ≤ (ℓ + 2 : ℕ) := by exact_mod_cast Nat.le_add_right ℓ 2
  have h12 : (1 : WithTop ℕ∞) ≤ (ℓ + 2 : ℕ) := by exact_mod_cast (by omega : 1 ≤ ℓ + 2)
  have hℓi : (ℓ : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top : (ℓ : ℕ∞) ≤ ⊤)
  obtain ⟨G, hG0, hGc, hG⟩ := exists_primitive hg hs
  obtain ⟨Li, hLi0, hLic, hLi1, hLi2⟩ := exists_liftMap_inverse hℓ0 hg0 hG0 (hg.of_le hℓ2)
    (hGc.of_le hℓ2) hG.self_of_nhds hs.self_of_nhds
  have hLit : Tendsto Li (𝓝 0) (𝓝 0) := by
    have h1 := hLic.continuousAt.tendsto
    rwa [hLi0] at h1
  have hgd : ∀ᶠ w in 𝓝 0, DifferentiableAt ℝ g w :=
    ((hg.of_le h12).eventually (by simp)).mono fun w hw => hw.differentiableAt (by simp)
  -- the derivative of the coordinates
  have hder : ∀ᶠ y in 𝓝 x₀, ∀ v : TangentSpace (𝓡 (2 * d + 1)) y,
      mvfderiv (𝓡 (2 * d + 1)) (fun y => liftMap g G (N.χ y)) y v =
        ((mvfderiv (𝓡 (2 * d + 1)) N.χ y v).2.2 + liouv g (plane d (N.χ y)) (N.dp y v),
          crd (fderiv ℝ g (plane d (N.χ y)) (N.dp y v)).1,
          crd (fderiv ℝ g (plane d (N.χ y)) (N.dp y v)).2) := by
    filter_upwards [N.eventually_mdifferentiableAt, N.tendsto_plane_χ.eventually hgd,
      N.tendsto_plane_χ.eventually hG] with y h1 h2 h3 v
    obtain ⟨h4, h5⟩ := fderiv_liftMap h2 h3
    rw [mvfderiv_comp_fderiv h4 h1, h5]
    rfl
  have h0 : plane d (N.χ x₀) = 0 := by rw [N.χ_zero, map_zero]
  refine ⟨{
    Ψ := fun y => liftMap g G (N.χ y)
    Φ := fun c => N.χi (Li c)
    Ψ_zero := by rw [N.χ_zero, liftMap_zero hg0 hG0]
    left_inv := ?_
    right_inv := ?_
    contMDiffAt_Ψ := ?_
    contMDiffAt_Φ := ?_
    form_eq := ?_
    flow_eq := ?_
    step := ?_
    Ps_axis := ?_
    Pu_axis := ?_ }⟩
  · filter_upwards [N.tendsto_χ.eventually hLi1, N.left_inv] with y h1 h2
    rw [h1, h2]
  · filter_upwards [hLit.eventually N.right_inv, hLi2] with c h1 h2
    rw [h1, h2]
  · have h1 : ContMDiffAt 𝓘(ℝ, DCoord d) 𝓘(ℝ, Coord d) ℓ (liftMap g G) (N.χ x₀) := by
      rw [N.χ_zero]
      exact (contDiffAt_liftMap (hg.of_le hℓ2) (hGc.of_le hℓ2)).contMDiffAt
    exact h1.comp x₀ (N.contMDiffAt_χ.of_le hℓi)
  · have h1 : ContMDiffAt 𝓘(ℝ, DCoord d) (𝓡 (2 * d + 1)) ℓ N.χi (Li 0) := by
      rw [hLi0]
      exact N.contMDiffAt_χi.of_le hℓi
    exact h1.comp (0 : Coord d) hLic.contMDiffAt
  · filter_upwards [hder, N.form_eq] with y h1 h2 v
    rw [h1, h2, liouv_apply, inner_eq_sum_crd (g (plane d (N.χ y))).2]
    have h3 : (N.dp y v).1 = (mvfderiv (𝓡 (2 * d + 1)) N.χ y v).1 := rfl
    have h4 : (plane d (N.χ y)).2 = (N.χ y).2.1 := rfl
    rw [h3, h4]
    simp only [liftMap]
    ring
  · filter_upwards [N.flow_eq] with p hp
    have h1 : plane d (N.χ p.2 + (0, 0, p.1)) = plane d (N.χ p.2) := by simp
    simp only [hp, liftMap, h1]
    refine Prod.ext ?_ rfl
    simp only [Prod.snd_add]
    ring
  · have h1 := eventually_step_fst P (N.planeFlow_zero hper) hg0 (N.shift_zero hper) hG0
      ((N.contDiffAt_planeFlow hper).of_le (by simp)) (hg.of_le h12)
      (by
        have h2 : ∀ᶠ w in 𝓝 0, DifferentiableAt ℝ (N.shift T₀) w :=
          (((N.contDiffAt_shift hper).of_le (m := 1) (by simp)).eventually (by simp)).mono
            fun w hw => hw.differentiableAt (by simp)
        filter_upwards [h2, N.eventually_shift hper] with w h3 h4
        exact h3.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext h4)) hG hstep
    filter_upwards [N.eventually_χ_flow hper, N.tendsto_plane_χ.eventually h1,
      N.tendsto_plane_χ.eventually hstep] with y h2 h3 h4
    have h5 : plane d (N.χ (A.flow T₀ y)) = N.planeFlow T₀ (plane d (N.χ y)) := by
      rw [h2]
      simp
    have h6 : (N.χ (A.flow T₀ y)).2.2 = (N.χ y).2.2 + N.shift T₀ (plane d (N.χ y)) := by
      rw [h2]
      simp
    refine ⟨fun i => ?_, fun i => ?_, ?_⟩
    · simp only [liftMap, h5]
      exact h4.1 i
    · simp only [liftMap, h5]
      exact h4.2 i
    · simp only [liftMap, h5, h6]
      linarith
  · intro v
    rw [hder.self_of_nhds, h0, hPs]
    rfl
  · intro v
    rw [hder.self_of_nhds, h0, hPu]
    rfl

end StrictChart

/-- **Normal coordinates exist** at a point with `φ^T₀ x₀ = x₀`, for every order of regularity and
with fixed weights and linear part. -/
theorem exists_normalCoord (hBLW : SymplecticFiniteJetTheorem) {d : ℕ} {M : Type u}
    [MetricSpace M] [CompactSpace M] [ChartedSpace (Model (2 * d + 1)) M]
    [IsManifold (𝓡 (2 * d + 1)) ∞ M]
    (A : ContactFlow d M) {x₀ : M} {T₀ : ℝ} (hT : 0 < T₀) (hper : A.flow T₀ x₀ = x₀) :
    ∃ (w : Fin d → ℝ≥0) (Lam : Matrix (Fin d) (Fin d) ℝ), ∀ ℓ : ℕ, 1 ≤ ℓ →
      ∃ P : LocalModel (Fin d), P.w = w ∧ P.Lam = Lam ∧ Nonempty (NormalCoord A x₀ T₀ ℓ P) := by
  obtain ⟨N⟩ := exists_strictChart A x₀
  obtain ⟨Θ, S, U, hΘ, hΘs, hΘu, hSU, hS, hU⟩ := N.exists_axes hT hper
  have hf0 := N.planeFlow_zero hper
  have hfc := N.contDiffAt_planeFlow hper
  have hfs : IsSymplecticAtZero (N.planeFlow T₀) :=
    isSymplecticAtZero_of_primitive hfc (N.contDiffAt_shift hper) (N.eventually_shift hper)
  have hΘ' : ∀ v w, stdSymp (Θ.symm v) (Θ.symm w) = stdSymp v w := fun v w => by
    rw [← hΘ, Θ.apply_symm_apply, Θ.apply_symm_apply]
  have hts : Tendsto Θ.symm (𝓝 0) (𝓝 0) := by
    have h1 := Θ.symm.continuous.tendsto 0
    rwa [map_zero] at h1
  have ht : Tendsto Θ (𝓝 0) (𝓝 0) := by
    have h1 := Θ.continuous.tendsto 0
    rwa [map_zero] at h1
  -- the return map in the linear coordinates
  let f : Model d × Model d → Model d × Model d := fun w => Θ (N.planeFlow T₀ (Θ.symm w))
  have hfd : ∀ᶠ w in 𝓝 0, DifferentiableAt ℝ (N.planeFlow T₀) w :=
    ((hfc.of_le (m := 1) (by simp)).eventually (by simp)).mono
      fun w hw => hw.differentiableAt (by simp)
  have hf1 : ∀ᶠ w in 𝓝 0, ∀ v, fderiv ℝ f w v =
      Θ (fderiv ℝ (N.planeFlow T₀) (Θ.symm w) (Θ.symm v)) := by
    filter_upwards [hts.eventually hfd] with w hw v
    have h1 : HasFDerivAt f _ w :=
      Θ.hasFDerivAt.comp w (hw.hasFDerivAt.comp w Θ.symm.hasFDerivAt)
    rw [h1.fderiv]
    rfl
  have hfc' : ContDiffAt ℝ ∞ f 0 := by
    refine Θ.contDiff.contDiffAt.comp (0 : Model d × Model d)
      (ContDiffAt.comp (g := N.planeFlow T₀) (0 : Model d × Model d) ?_
        Θ.symm.contDiff.contDiffAt)
    rwa [map_zero]
  have hfs' : IsSymplecticAtZero f := by
    filter_upwards [hf1, hts.eventually hfs] with w h1 h2 v v'
    rw [h1, h1, hΘ, h2, hΘ']
  obtain ⟨w, Lam, hP⟩ := exists_normal_form hBLW f
    (by simp only [f, map_zero, hf0]) hfc' hfs' S U
    (fun v => by
      rw [hf1.self_of_nhds, map_zero]
      exact hSU v) hS hU
  refine ⟨w, Lam, fun ℓ hℓ => ?_⟩
  obtain ⟨P, ψ, B, B', hw, hLam, hψ0, hψ, hψs, hψd, hstep⟩ := hP (ℓ + 2) (by omega)
  refine ⟨P, hw, hLam, ?_⟩
  -- the conjugacy in the chart
  let g : Model d × Model d → Model d × Model d := fun w => ψ (Θ w)
  have h12 : (1 : WithTop ℕ∞) ≤ (ℓ + 2 : ℕ) := by exact_mod_cast (by omega : 1 ≤ ℓ + 2)
  have hψ1 : ∀ᶠ w in 𝓝 0, DifferentiableAt ℝ ψ w :=
    ((hψ.of_le h12).eventually (by simp)).mono fun w hw => hw.differentiableAt (by simp)
  have hg1 : ∀ᶠ w in 𝓝 0, ∀ v, fderiv ℝ g w v = fderiv ℝ ψ (Θ w) (Θ v) := by
    filter_upwards [ht.eventually hψ1] with w hw v
    have h1 : HasFDerivAt g _ w := hw.hasFDerivAt.comp w Θ.hasFDerivAt
    rw [h1.fderiv]
    rfl
  have hg10 : ∀ v, fderiv ℝ g 0 v = (B (Θ v).1, B' (Θ v).2) := fun v => by
    rw [hg1.self_of_nhds, map_zero, hψd]
  refine N.nonempty_normalCoord hper hℓ P (g := g) (by simp only [g, map_zero, hψ0]) ?_ ?_ ?_ ?_ ?_
  · refine ContDiffAt.comp (g := ψ) (0 : Model d × Model d) ?_ Θ.contDiff.contDiffAt
    rwa [map_zero]
  · filter_upwards [hg1, ht.eventually hψs] with w h1 h2 v v'
    rw [h1, h1, h2, hΘ]
  · filter_upwards [ht.eventually hstep] with w h1
    have h2 : f (Θ w) = Θ (N.planeFlow T₀ w) := by simp only [f, Θ.symm_apply_apply]
    rw [h2] at h1
    exact h1
  · intro v
    rw [hg10, hΘs, map_zero]
  · intro v
    rw [hg10, hΘu, map_zero]

end ContactRigidity
