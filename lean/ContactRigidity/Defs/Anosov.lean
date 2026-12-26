-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib
public import ContactRigidity.Defs.Basic

/-!
# The Reeb flow is smooth
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open TauCeti Bundle

namespace ContactRigidity

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [T2Space M]

/-- The Reeb flow of a contact form on a closed manifold is a smooth flow with the Reeb field as
generator. -/
theorem isSmoothFlow_reebFlow {α : SmoothForm (𝓡 n) M ℝ 1} (hα : α.IsContactForm) :
    IsSmoothFlow α.reebVectorField (reebFlow α hα) where
  smooth := contMDiff_globalFlow_uncurry (n := ⊤)
    (isCompleteVectorField_of_compactSpace (reeb_contMDiff_one hα)) le_top
    hα.contMDiff_reebVectorField
  integral := isMIntegralCurve_globalFlow (reeb_contMDiff_one hα)
    (isCompleteVectorField_of_compactSpace (reeb_contMDiff_one hα))

end ContactRigidity
