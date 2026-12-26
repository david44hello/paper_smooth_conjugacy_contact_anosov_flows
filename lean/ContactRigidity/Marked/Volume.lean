-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Defs.Anosov
public import ContactRigidity.Marked.VolCotangent
public import ContactRigidity.Marked.VolSymplectization

/-!
# Equal volumes

A diffeomorphism of the unit bundles that preserves the canonical contact forms gives equal volumes.
It extends to a homogeneous symplectic diffeomorphism of the nonzero covectors, so the unit disc
bundles have the same Liouville measure. This measure is the Riemannian volume of the base times a
constant that depends on the dimension only.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open TauCeti Bundle Module Set MeasureTheory

namespace ContactRigidity

noncomputable section

universe u

theorem finrank_cotangentModel (d : ℕ) :
    finrank ℝ (Model (d + 1) × (Model (d + 1) →L[ℝ] ℝ)) = 2 * (d + 1) := by
  have h1 : finrank ℝ (Model (d + 1) →L[ℝ] ℝ) = d + 1 := by
    have h2 := (LinearMap.toContinuousLinearMap :
      (Model (d + 1) →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (Model (d + 1) →L[ℝ] ℝ)).finrank_eq
    rw [← h2, Module.finrank_linearMap, finrank_euclideanSpace_fin, Module.finrank_self, mul_one]
  rw [Module.finrank_prod, h1, finrank_euclideanSpace_fin]
  omega

instance (d : ℕ) : Fact (finrank ℝ (Model (d + 1) × (Model (d + 1) →L[ℝ] ℝ)) = 2 * (d + 1)) :=
  ⟨finrank_cotangentModel d⟩

/-- The volume of a closed manifold in terms of the Liouville measure of its unit disc bundle. -/
theorem ClosedManifold.volume_eq_liouvilleMeasure {d : ℕ} (N : ClosedManifold.{u} d)
    [SecondCountableTopology N] [MeasurableSpace (CotangentBundle (𝓡 (d + 1)) N)]
    [BorelSpace (CotangentBundle (𝓡 (d + 1)) N)] :
    ENNReal.ofReal √(Matrix.gram ℝ (finBasis ℝ (Model (d + 1)))).det *
      (CotangentBundle.symplecticForm (𝓡 (d + 1)) N).liouvilleMeasure (d + 1)
        (puncturedDisc (𝓡 (d + 1)) N) =
      discFactor (Model (d + 1)) (d + 1) * N.volume := by
  let _ : MeasurableSpace N := borel N
  have : BorelSpace N := ⟨rfl⟩
  exact liouvilleMeasure_disc (I := 𝓡 (d + 1)) (M := N) (n := d + 1)

theorem volume_eq_of_mpullback {d : ℕ} (N N' : ClosedManifold.{u} d)
    (h : UnitBundle d N ≃ₘ^∞⟮𝓡 (2 * d + 1), 𝓡 (2 * d + 1)⟯ UnitBundle d N')
    (hh : SmoothForm.mpullback h h.contMDiff (canonicalForm d N') = canonicalForm d N) :
    N.volume = N'.volume := by
  have : SecondCountableTopology N := ChartedSpace.secondCountable_of_sigmaCompact (Model (d + 1)) N
  have : SecondCountableTopology N' :=
    ChartedSpace.secondCountable_of_sigmaCompact (Model (d + 1)) N'
  let _ : MeasurableSpace (CotangentBundle (𝓡 (d + 1)) N) := borel _
  have : BorelSpace (CotangentBundle (𝓡 (d + 1)) N) := ⟨rfl⟩
  let _ : MeasurableSpace (CotangentBundle (𝓡 (d + 1)) N') := borel _
  have : BorelSpace (CotangentBundle (𝓡 (d + 1)) N') := ⟨rfl⟩
  have h1 := N.volume_eq_liouvilleMeasure
  have h2 := N'.volume_eq_liouvilleMeasure
  have h3 : (CotangentBundle.symplecticForm (𝓡 (d + 1)) N).liouvilleMeasure (d + 1)
      (puncturedDisc (𝓡 (d + 1)) N) =
      (CotangentBundle.symplecticForm (𝓡 (d + 1)) N').liouvilleMeasure (d + 1)
        (puncturedDisc (𝓡 (d + 1)) N') := liouvilleMeasure_disc_eq h hh
  rw [h3, h2] at h1
  exact ((ENNReal.mul_right_inj discFactor_ne_zero discFactor_ne_top).1 h1).symm

end

end ContactRigidity
