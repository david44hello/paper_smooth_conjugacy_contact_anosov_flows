-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Defs.Anosov
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Cosphere.Symplectization
public import TauCeti.Geometry.Contact.Symplectization.Lift
public import TauCeti.Geometry.Symplectic.Manifold.LiouvilleMeasure
public import TauCeti.Topology.FiberBundle.Countable

/-!
# The extension of a contact diffeomorphism to the nonzero covectors

A diffeomorphism `h : S*M → S*M'` that pulls the canonical contact form back to the canonical
contact form extends to a homogeneous diffeomorphism of the bundles of nonzero covectors. The
extension preserves the canonical symplectic form and the norm of covectors, so the unit disc
bundles have the same Liouville measure. -/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal
open TauCeti Bundle Module Set MeasureTheory

namespace ContactRigidity

noncomputable section

variable {d : ℕ} {M M' : Type*} [TopologicalSpace M] [ChartedSpace (Model (d + 1)) M]
  [IsManifold (𝓡 (d + 1)) ∞ M] [RiemannianBundle (fun x : M => TangentSpace (𝓡 (d + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡 (d + 1)) ∞ (Model (d + 1))
    (fun x : M => TangentSpace (𝓡 (d + 1)) x)]
  [TopologicalSpace M'] [ChartedSpace (Model (d + 1)) M']
  [IsManifold (𝓡 (d + 1)) ∞ M'] [RiemannianBundle (fun x : M' => TangentSpace (𝓡 (d + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡 (d + 1)) ∞ (Model (d + 1))
    (fun x : M' => TangentSpace (𝓡 (d + 1)) x)]

variable (d M) in
theorem isClosed_codisc : IsClosed (CotangentBundle.codiscBundle (𝓡 (d + 1)) M) :=
  haveI : IsContMDiffRiemannianBundle (𝓡 (d + 1)) 0 (Model (d + 1))
      (fun x : M => TangentSpace (𝓡 (d + 1)) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  CotangentBundle.isClosed_codiscBundle

variable (d M) in
/-- The canonical contact form on the unit cosphere bundle with its own model space. -/
def cosphereForm : SmoothForm
    𝓘(ℝ, Fin (finrank ℝ (Model (d + 1) × (Model (d + 1) →L[ℝ] ℝ)) - 1) → ℝ)
    (CotangentBundle.cosphereBundle (𝓡 (d + 1)) M) ℝ 1 :=
  SmoothForm.mpullback Subtype.val CotangentBundle.isSmoothEmbedding_coe_cosphereBundle.contMDiff
    (CotangentBundle.liouvilleForm (𝓡 (d + 1)) M)

/-- A diffeomorphism of the unit bundles as a diffeomorphism of the unit cosphere bundles. -/
def cosphereDiffeomorph (h : UnitBundle d M ≃ₘ^∞⟮𝓡 (2 * d + 1), 𝓡 (2 * d + 1)⟯ UnitBundle d M') :
    CotangentBundle.cosphereBundle (𝓡 (d + 1)) M ≃ₘ^∞⟮
      𝓘(ℝ, Fin (finrank ℝ (Model (d + 1) × (Model (d + 1) →L[ℝ] ℝ)) - 1) → ℝ),
      𝓘(ℝ, Fin (finrank ℝ (Model (d + 1) × (Model (d + 1) →L[ℝ] ℝ)) - 1) → ℝ)⟯
      CotangentBundle.cosphereBundle (𝓡 (d + 1)) M' :=
  ((unitDiffeomorph d M).symm.trans h).trans (unitDiffeomorph d M')

theorem mpullback_cosphereDiffeomorph
    (h : UnitBundle d M ≃ₘ^∞⟮𝓡 (2 * d + 1), 𝓡 (2 * d + 1)⟯ UnitBundle d M')
    (hh : SmoothForm.mpullback h h.contMDiff (canonicalForm d M') = canonicalForm d M) :
    SmoothForm.mpullback (cosphereDiffeomorph h) (cosphereDiffeomorph h).contMDiff
      (cosphereForm d M') = cosphereForm d M := by
  have h1 : canonicalForm d M = SmoothForm.mpullback (unitDiffeomorph d M)
      (unitDiffeomorph d M).contMDiff (cosphereForm d M) := canonicalForm_eq d M
  have h2 : canonicalForm d M' = SmoothForm.mpullback (unitDiffeomorph d M')
      (unitDiffeomorph d M').contMDiff (cosphereForm d M') := canonicalForm_eq d M'
  have h3 := congrArg (SmoothForm.mpullback (unitDiffeomorph d M).symm
    (unitDiffeomorph d M).symm.contMDiff) hh
  rw [h1, h2, SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_mpullback] at h3
  have h4 : (unitDiffeomorph d M) ∘ (unitDiffeomorph d M).symm = id :=
    funext (unitDiffeomorph d M).apply_symm_apply
  simp only [h4, SmoothForm.mpullback_id] at h3
  exact h3

/-- The homogeneous extension `eᵗ v ↦ eᵗ h(v)` to the nonzero covectors. -/
def puncturedDiffeomorph
    (h : UnitBundle d M ≃ₘ^∞⟮𝓡 (2 * d + 1), 𝓡 (2 * d + 1)⟯ UnitBundle d M') :
    CotangentBundle.punctured (𝓡 (d + 1)) M ≃ₘ^∞⟮
      (𝓡 (d + 1)).prod 𝓘(ℝ, Model (d + 1) →L[ℝ] ℝ), (𝓡 (d + 1)).prod 𝓘(ℝ, Model (d + 1) →L[ℝ] ℝ)⟯
      CotangentBundle.punctured (𝓡 (d + 1)) M' :=
  ((CotangentBundle.cosphereSymplectizationDiffeomorph (𝓡 (d + 1)) M).symm.trans
    ((cosphereDiffeomorph h).symplectizationLift (fun _ => 1) contMDiff_const
      fun _ => one_ne_zero)).trans
    (CotangentBundle.cosphereSymplectizationDiffeomorph (𝓡 (d + 1)) M')

theorem norm_puncturedDiffeomorph
    (h : UnitBundle d M ≃ₘ^∞⟮𝓡 (2 * d + 1), 𝓡 (2 * d + 1)⟯ UnitBundle d M')
    (z : CotangentBundle.punctured (𝓡 (d + 1)) M) :
    ‖(puncturedDiffeomorph h z).val.snd‖ = ‖z.val.snd‖ := by
  obtain ⟨p, hp⟩ : ∃ p, CotangentBundle.cosphereSymplectizationDiffeomorph (𝓡 (d + 1)) M p = z :=
    ⟨_, (CotangentBundle.cosphereSymplectizationDiffeomorph (𝓡 (d + 1)) M).apply_symm_apply z⟩
  have h1 : puncturedDiffeomorph h
      (CotangentBundle.cosphereSymplectizationDiffeomorph (𝓡 (d + 1)) M p) =
      CotangentBundle.cosphereSymplectizationDiffeomorph (𝓡 (d + 1)) M'
        ((cosphereDiffeomorph h).symplectizationLift (fun _ => 1) contMDiff_const
          (fun _ => one_ne_zero) p) := by
    simp only [puncturedDiffeomorph, Diffeomorph.coe_trans, Function.comp_apply,
      Diffeomorph.symm_apply_apply]
  rw [← hp, h1, CotangentBundle.norm_snd_cosphereSymplectizationDiffeomorph,
    CotangentBundle.norm_snd_cosphereSymplectizationDiffeomorph,
    Diffeomorph.symplectizationLift_apply]
  simp

variable (d M) in
/-- The canonical symplectic form on the nonzero covectors. -/
def puncturedForm : SmoothTwoForm ((𝓡 (d + 1)).prod 𝓘(ℝ, Model (d + 1) →L[ℝ] ℝ))
    (CotangentBundle.punctured (𝓡 (d + 1)) M) :=
  SmoothForm.mpullback Subtype.val contMDiff_subtypeVal
    (CotangentBundle.symplecticForm (𝓡 (d + 1)) M)

theorem mpullback_puncturedDiffeomorph
    (h : UnitBundle d M ≃ₘ^∞⟮𝓡 (2 * d + 1), 𝓡 (2 * d + 1)⟯ UnitBundle d M')
    (hh : SmoothForm.mpullback h h.contMDiff (canonicalForm d M') = canonicalForm d M) :
    SmoothForm.mpullback (puncturedDiffeomorph h) (puncturedDiffeomorph h).contMDiff
      (puncturedForm d M') = puncturedForm d M := by
  set Φ := CotangentBundle.cosphereSymplectizationDiffeomorph (𝓡 (d + 1)) M
  set Φ' := CotangentBundle.cosphereSymplectizationDiffeomorph (𝓡 (d + 1)) M'
  set L := (cosphereDiffeomorph h).symplectizationLift (fun _ => 1) contMDiff_const
    fun _ => one_ne_zero
  have h1 : SmoothForm.mpullback Φ Φ.contMDiff (-puncturedForm d M) =
      mextDerivₗ _ 1 (cosphereForm d M).symplectization := by
    rw [puncturedForm, ← map_neg]
    exact CotangentBundle.mpullback_cosphereSymplectizationDiffeomorph_neg_symplecticForm
  have h2 : SmoothForm.mpullback Φ' Φ'.contMDiff (-puncturedForm d M') =
      mextDerivₗ _ 1 (cosphereForm d M').symplectization := by
    rw [puncturedForm, ← map_neg]
    exact CotangentBundle.mpullback_cosphereSymplectizationDiffeomorph_neg_symplecticForm
  have h3 : SmoothForm.mpullback L L.contMDiff
      (mextDerivₗ _ 1 (cosphereForm d M').symplectization) =
      mextDerivₗ _ 1 (cosphereForm d M).symplectization :=
    (cosphereDiffeomorph h).mpullback_symplectizationLift_mextDerivₗ_symplectization
      contMDiff_const (fun _ => one_pos) fun x => by
        rw [mpullback_cosphereDiffeomorph h hh, one_smul]
  rw [← h2, ← h1] at h3
  have h4 := congrArg (SmoothForm.mpullback Φ.symm Φ.symm.contMDiff) h3
  rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_mpullback] at h4
  have h5 : Φ ∘ Φ.symm = id := funext Φ.apply_symm_apply
  simp only [h5, SmoothForm.mpullback_id] at h4
  rw [map_neg] at h4
  exact neg_injective h4

variable [Fact (finrank ℝ (Model (d + 1) × (Model (d + 1) →L[ℝ] ℝ)) = 2 * (d + 1))]
  [SecondCountableTopology M] [SecondCountableTopology M']
  [MeasurableSpace (CotangentBundle (𝓡 (d + 1)) M)] [BorelSpace (CotangentBundle (𝓡 (d + 1)) M)]
  [MeasurableSpace (CotangentBundle (𝓡 (d + 1)) M')] [BorelSpace (CotangentBundle (𝓡 (d + 1)) M')]

omit [SecondCountableTopology M'] [MeasurableSpace (CotangentBundle (𝓡 (d + 1)) M')]
  [BorelSpace (CotangentBundle (𝓡 (d + 1)) M')] in
/-- The unit disc bundle without the zero section, inside the manifold of nonzero covectors. -/
theorem liouvilleMeasure_puncturedForm :
    (puncturedForm d M).liouvilleMeasure (d + 1) {z | ‖z.val.snd‖ ≤ 1} =
      (CotangentBundle.symplecticForm (𝓡 (d + 1)) M).liouvilleMeasure (d + 1)
        {z | z.snd ≠ 0 ∧ ‖z.snd‖ ≤ 1} := by
  have h1 := SmoothTwoForm.map_liouvilleMeasure_mpullback_subtypeVal (n := d + 1)
    (σ := CotangentBundle.symplecticForm (𝓡 (d + 1)) M) (CotangentBundle.punctured (𝓡 (d + 1)) M)
  have h2 : MeasurableSet (CotangentBundle.codiscBundle (𝓡 (d + 1)) M) :=
    (isClosed_codisc d M).measurableSet
  have h3 := congrArg (fun μ : Measure (CotangentBundle (𝓡 (d + 1)) M) =>
    μ (CotangentBundle.codiscBundle (𝓡 (d + 1)) M)) h1
  rw [Measure.map_apply measurable_subtypeVal h2, Measure.restrict_apply h2] at h3
  refine Eq.trans ?_ (h3.trans ?_)
  · congr 1
    ext z
    exact CotangentBundle.mem_codiscBundle.symm
  · congr 1
    ext z
    rw [mem_inter_iff, CotangentBundle.mem_codiscBundle, SetLike.mem_coe,
      CotangentBundle.mem_punctured]
    exact and_comm

theorem liouvilleMeasure_disc_eq
    (h : UnitBundle d M ≃ₘ^∞⟮𝓡 (2 * d + 1), 𝓡 (2 * d + 1)⟯ UnitBundle d M')
    (hh : SmoothForm.mpullback h h.contMDiff (canonicalForm d M') = canonicalForm d M) :
    (CotangentBundle.symplecticForm (𝓡 (d + 1)) M).liouvilleMeasure (d + 1)
        {z | z.snd ≠ 0 ∧ ‖z.snd‖ ≤ 1} =
      (CotangentBundle.symplecticForm (𝓡 (d + 1)) M').liouvilleMeasure (d + 1)
        {z | z.snd ≠ 0 ∧ ‖z.snd‖ ≤ 1} := by
  rw [← liouvilleMeasure_puncturedForm, ← liouvilleMeasure_puncturedForm]
  have h1 := (puncturedDiffeomorph h).toHomeomorph.measurePreserving_liouvilleMeasure
    (n := d + 1) (σ := puncturedForm d M) (τ := puncturedForm d M')
    ((puncturedDiffeomorph h).contMDiff.mdifferentiable (by simp)) (by
      have h2 := congrArg Subtype.val (mpullback_puncturedDiffeomorph h hh)
      rwa [SmoothForm.coe_mpullback] at h2)
  have h3 : MeasurableSet {z : CotangentBundle.punctured (𝓡 (d + 1)) M' | ‖z.val.snd‖ ≤ 1} := by
    convert (isClosed_codisc d M').measurableSet.preimage measurable_subtypeVal using 1
    ext z
    exact CotangentBundle.mem_codiscBundle.symm
  rw [← h1.measure_preimage h3.nullMeasurableSet]
  congr 1
  ext z
  change _ ↔ ‖(puncturedDiffeomorph h z).val.snd‖ ≤ 1
  rw [norm_puncturedDiffeomorph]
  rfl

end

end ContactRigidity
