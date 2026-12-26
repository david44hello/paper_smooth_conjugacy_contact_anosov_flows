-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Local.ContactLift
public import ContactRigidity.Local.NormalCoord
public import TauCeti.Geometry.Contact.Darboux.Strict

/-!
# A strict Darboux chart that straightens the Reeb flow

In a strict Darboux chart `(q, p, z)` with contact form `dz - ⟨p, dq⟩` the Reeb flow is translation
in `z`.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open TauCeti Bundle Metric Set Filter

namespace ContactRigidity

universe u

/-- A strict Darboux chart at `x₀`, in which the flow is translation in `z`. -/
structure StrictChart {d : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model (2 * d + 1)) M]
    [IsManifold (𝓡 (2 * d + 1)) ∞ M] (A : ContactFlow d M) (x₀ : M) where
  /-- The coordinates. -/
  χ : M → DCoord d
  /-- The inverse of the coordinates. -/
  χi : DCoord d → M
  χ_zero : χ x₀ = 0
  left_inv : ∀ᶠ y in 𝓝 x₀, χi (χ y) = y
  right_inv : ∀ᶠ c in 𝓝 0, χ (χi c) = c
  contMDiffAt_χ : ContMDiffAt (𝓡 (2 * d + 1)) 𝓘(ℝ, DCoord d) ∞ χ x₀
  contMDiffAt_χi : ContMDiffAt 𝓘(ℝ, DCoord d) (𝓡 (2 * d + 1)) ∞ χi 0
  form_eq : ∀ᶠ y in 𝓝 x₀, ∀ v : TangentSpace (𝓡 (2 * d + 1)) y, A.form.val y ![v] =
    (mvfderiv (𝓡 (2 * d + 1)) χ y v).2.2 -
      inner ℝ (χ y).2.1 (mvfderiv (𝓡 (2 * d + 1)) χ y v).1
  flow_eq : ∀ᶠ p : ℝ × M in 𝓝 (0, x₀), χ (A.flow p.1 p.2) = χ p.2 + (0, 0, p.1)

variable {d : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model (2 * d + 1)) M]
  [IsManifold (𝓡 (2 * d + 1)) ∞ M]

theorem exists_strictChart [T2Space M] (A : ContactFlow d M) (x₀ : M) :
    Nonempty (StrictChart A x₀) := by
  obtain ⟨c, hs, h0, hform⟩ := A.isContact.exists_strictDarbouxChart_of_finrank_eq (n := d)
    finrank_euclideanSpace_fin x₀
  have hcs : ∀ y ∈ c.source, ContMDiffAt (𝓡 (2 * d + 1)) 𝓘(ℝ, DCoord d) ∞ c y := fun y hy =>
    c.contMDiffOn.contMDiffAt (c.open_source.mem_nhds hy)
  have hreeb : ∀ y ∈ c.source, mfderiv (𝓡 (2 * d + 1)) 𝓘(ℝ, DCoord d) c y
      (A.form.reebVectorField y) = ((0, 0, 1) : DCoord d) := by
    intro y hy
    have h2 : IsLocalDiffeomorphAt (𝓡 (2 * d + 1)) 𝓘(ℝ, DCoord d) ∞ c y :=
      PartialDiffeomorph.isLocalDiffeomorphAt _ _ _ c hy
    have h3 := SmoothForm.mfderiv_reebVectorField_of_mpullback_eventuallyEq
      (β := innerProductContactForm (Model d)) (α := A.form) ((hcs y hy).of_le (by simp))
      (h2.isInvertible_mfderiv (by simp)).bijective
      (by
        filter_upwards [c.open_source.mem_nhds hy] with x hx
        refine ContinuousAlternatingMap.ext fun v => ?_
        have h4 : v = ![v 0] := by
          funext i
          fin_cases i
          rfl
        rw [h4, mpullback_apply_one]
        exact hform x hx (v 0))
      (SmoothForm.isContactForm_iff_forall_isContactFormAt.1
        (isContactForm_innerProductContactForm (Model d)) _)
    exact h3.trans (reebVectorField_innerProductContactForm (Model d) (c y))
  have hcont : Continuous fun p : ℝ × M => A.flow p.1 p.2 := A.smooth.smooth.continuous
  have hflow : ∀ᶠ p : ℝ × M in 𝓝 (0, x₀), c (A.flow p.1 p.2) = c p.2 + (0, 0, p.1) := by
    have h1 : ∀ᶠ p : ℝ × M in 𝓝 (0, x₀), A.flow p.1 p.2 ∈ c.source := by
      refine hcont.continuousAt.eventually_mem (c.open_source.mem_nhds ?_)
      simpa using hs
    rw [nhds_prod_eq, eventually_prod_iff] at h1
    obtain ⟨pa, hpa, pb, hpb, h2⟩ := h1
    obtain ⟨r, hr, hr1⟩ := Metric.eventually_nhds_iff_ball.1 hpa
    rw [nhds_prod_eq, eventually_prod_iff]
    refine ⟨fun t => t ∈ ball (0 : ℝ) r, ball_mem_nhds _ hr, pb, hpb, fun {t} ht {y} hy => ?_⟩
    let q : ℝ → DCoord d := fun t => c (A.flow t y) - (0, 0, t)
    have hq : ∀ t ∈ ball (0 : ℝ) r, HasFDerivAt q (0 : ℝ →L[ℝ] DCoord d) t := by
      intro t ht
      have h3 := h2 (hr1 t ht) hy
      have h4 := ((hcs _ h3).mdifferentiableAt (by simp)).hasMFDerivAt.comp t
        (A.smooth.integral y t)
      have h5 : HasFDerivAt (fun t => c (A.flow t y))
          (ContinuousLinearMap.toSpanSingleton ℝ ((0, 0, 1) : DCoord d)) t := by
        refine h4.hasFDerivAt.congr_fderiv ?_
        refine ContinuousLinearMap.ext_ring ?_
        have h6 : mfderiv (𝓡 (2 * d + 1)) 𝓘(ℝ, DCoord d) c (A.flow t y)
            ((1 : ℝ) • A.form.reebVectorField (A.flow t y)) = ((0, 0, 1) : DCoord d) := by
          rw [one_smul]
          exact hreeb _ h3
        refine Eq.trans h6 ?_
        exact (one_smul ℝ ((0, 0, 1) : DCoord d)).symm
      have h7 : HasFDerivAt (fun t : ℝ => ((0, 0, t) : DCoord d))
          (ContinuousLinearMap.toSpanSingleton ℝ ((0, 0, 1) : DCoord d)) t := by
        have h8 :=
          (ContinuousLinearMap.toSpanSingleton ℝ ((0, 0, 1) : DCoord d)).hasFDerivAt (x := t)
        refine h8.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
        simp
      refine (h5.sub h7).congr_fderiv (sub_self _)
    have h9 : q t = q 0 := (convex_ball (0 : ℝ) r).is_const_of_fderivWithin_eq_zero
      (𝕜 := ℝ) (fun x hx => (hq x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [fderivWithin_of_isOpen isOpen_ball hx, (hq x hx).fderiv]) ht
      (mem_ball_self hr)
    have h10 : c (A.flow t y) - (0, 0, t) = c y := by
      refine h9.trans ?_
      simp [q]
    exact sub_eq_iff_eq_add.1 h10
  have ht0 : (0 : DCoord d) ∈ c.target := h0 ▸ c.map_source hs
  refine ⟨⟨c, c.symm, h0, ?_, ?_, hcs x₀ hs, ?_, ?_, hflow⟩⟩
  · filter_upwards [c.open_source.mem_nhds hs] with y hy using c.left_inv hy
  · filter_upwards [c.open_target.mem_nhds ht0] with y hy using c.right_inv hy
  · exact c.symm.contMDiffOn.contMDiffAt (c.open_target.mem_nhds ht0)
  · filter_upwards [c.open_source.mem_nhds hs] with y hy v
    rw [← hform y hy v]
    exact innerProductContactForm_apply (Model d) (c y) _

end ContactRigidity
