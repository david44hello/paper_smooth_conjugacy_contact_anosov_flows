-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Marked.FreeFlow

/-!
# Closed geodesics and deck transformations

An orbit of the geodesic flow of the universal cover that a deck transformation shifts by `T > 0`
projects to a closed geodesic of length `T`, and the deck transformation is its homotopy class.
-/

@[expose] public section

open scoped Manifold ContDiff Topology TauCeti unitInterval
open TauCeti Bundle Module Set

namespace ContactRigidity

universe u

/-- A path in the universal cover from `z` to `γ⁻¹ • z` projects to a loop whose class, moved to the
base point along the path class of `z`, is `γ`. -/
theorem exists_path_of_lift {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] {x₀ : X} (γ : FundamentalGroup X x₀)
    (g : C(I, UniversalCover x₀)) (h : g 1 = γ⁻¹ • g 0) :
    ∃ (y : X) (p : Path y y) (δ : Path x₀ y), (∀ t, p t = (g t).proj) ∧
      γ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((δ.trans p).trans δ.symm)) := by
  obtain ⟨y, q, hq⟩ : ∃ (y : X) (q : Path.Homotopic.Quotient x₀ y), g 0 = UniversalCover.mk y q :=
    ⟨(g 0).proj, (g 0).path, rfl⟩
  obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  have h0 : (g 0).proj = y := by rw [hq]
  have h1 : (g 1).proj = y := by rw [h, UniversalCover.proj_smul, h0]
  let p : Path y y :=
    { toFun := fun t => (g t).proj
      continuous_toFun := (UniversalCover.continuous_proj x₀).comp g.continuous
      source' := h0
      target' := h1 }
  refine ⟨y, p, δ, fun t => rfl, ?_⟩
  have h2 := (UniversalCover.isCoveringMap x₀).monodromy_eq_apply_one (γ := p)
    (e := ⟨UniversalCover.mk y (Path.Homotopic.Quotient.mk δ), rfl⟩) (Γ := g) rfl hq
  have h3 := UniversalCover.monodromy_mk (Path.Homotopic.Quotient.mk δ)
    (Path.Homotopic.Quotient.mk p)
  rw [h2, h, hq, UniversalCover.inv_smul_mk] at h3
  have h4 := eq_of_heq ((UniversalCover.mk.injEq _ _ _ _).mp h3).2
  have h5 : FundamentalGroup.toPath γ = ((Path.Homotopic.Quotient.mk δ).trans
      (Path.Homotopic.Quotient.mk p)).trans (Path.Homotopic.Quotient.mk δ).symm := by
    rw [← h4, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm]
  exact CategoryTheory.End.ext h5

variable {d : ℕ} {N : ClosedManifold.{u} d} {x₀ : N}

/-- An orbit of the geodesic flow of the universal cover that a deck transformation shifts by
`T > 0` is a closed geodesic of length `T` in the free homotopy class of that transformation. -/
theorem hasGeodesicLength_of_flow_eq {γ : FundamentalGroup N x₀} {T : ℝ} (hT : 0 < T)
    {v : UnitBundle d (UniversalCover x₀)} (h : geodesicFlow d _ T v = unitDeck γ⁻¹ v) :
    HasGeodesicLength N x₀ γ T := by
  have h0 := (isSmoothFlow_reebFlow (isContactForm_canonicalForm d N)).integral (unitProj N x₀ v)
  have hflow : ∀ t, UniversalCover.proj (geodesicFlow d _ t v).foot =
      (reebFlow (canonicalForm d N) (isContactForm_canonicalForm d N) t (unitProj N x₀ v)).foot :=
    fun t => by rw [reebFlow_eq, ← unitProj_flow, foot_unitProj]
  let c : ℝ → N := fun t =>
    (reebFlow (canonicalForm d N) (isContactForm_canonicalForm d N) t (unitProj N x₀ v)).foot
  let g : C(I, UniversalCover x₀) :=
    ⟨fun t => (geodesicFlow d (UniversalCover x₀) (T * t) v).foot,
      UnitBundle.continuous_foot.comp ((continuous_geodesicFlow x₀).comp (by fun_prop :
        Continuous fun t : I => ((T * t : ℝ), v)))⟩
  have hg : g 1 = γ⁻¹ • g 0 := by
    have h1 : g 1 = (geodesicFlow d (UniversalCover x₀) T v).foot := by simp [g]
    have h2 : g 0 = v.foot := by simp [g, geodesicFlow_zero]
    rw [h1, h2, h, foot_unitDeck]
  obtain ⟨y, p, δ, hp, hγ⟩ := exists_path_of_lift γ g hg
  refine ⟨hT, c, ⟨isGeodesicCurve_foot h0,
      fun t => (congrArg norm (Manifold.curveVelocity_apply (γ := c) (t := t))).symm.trans
    (norm_curveVelocity_foot h0 t)⟩, fun t => ?_,
    y, p, δ, fun t => (hp t).trans (hflow _), hγ⟩
  have h3 : geodesicFlow d N T (unitProj N x₀ v) = unitProj N x₀ v := by
    rw [← unitProj_flow, h, unitProj_unitDeck]
  show (reebFlow (canonicalForm d N) (isContactForm_canonicalForm d N) (t + T) _).foot = _
  rw [Flow.map_add, reebFlow_eq N T, h3]

end ContactRigidity
