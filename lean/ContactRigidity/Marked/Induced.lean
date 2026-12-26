-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Marked.FreeFlow
public import ContactRigidity.Defs.Anosov
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
public import TauCeti.Geometry.Manifold.Submersion.Split
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance

/-!
# The induced map on oriented geodesics

A diffeomorphism between the unit bundles of the universal covers that conjugates the geodesic flows
and preserves the canonical forms induces a diffeomorphism between the spaces of oriented geodesics.
It preserves the reduced symplectic forms and the Liouville currents. If the diffeomorphism is
equivariant, then the induced map is the one that the isomorphism of the fundamental groups gives on
pairs of end points.
-/

@[expose] public section

open scoped Manifold ContDiff Topology TauCeti
open TauCeti Bundle Module Set MeasureTheory

namespace ContactRigidity

universe u

variable {d : ℕ} {N N' : ClosedManifold.{u} d} {x₀ : N} {x₀' : N'}

namespace GeodesicSpace

theorem isSubmersion_q (G : GeodesicSpace N x₀) :
    Manifold.IsSubmersion (𝓡 (2 * d + 1)) (𝓡 (2 * d)) ∞ G.q :=
  (G.contMDiff_q.isSubmersionOfComplement_of_surjective_mfderiv (by simp) G.submersion).isSubmersion

theorem exists_induced (G : GeodesicSpace N x₀) (G' : GeodesicSpace N' x₀')
    {H : UnitBundle d (UniversalCover x₀) → UnitBundle d (UniversalCover x₀')}
    (hH : ContMDiff (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) ∞ H)
    (hf : ∀ t v, H (geodesicFlow d _ t v) = geodesicFlow d _ t (H v)) :
    ∃ k : G → G', ContMDiff (𝓡 (2 * d)) (𝓡 (2 * d)) ∞ k ∧ ∀ v, k (G.q v) = G'.q (H v) := by
  have h1 : ∀ v, G'.q (H (Function.surjInv G.surjective (G.q v))) = G'.q (H v) := fun v => by
    obtain ⟨t, ht⟩ := (G.fibre _ _).1 (Function.surjInv_eq G.surjective (G.q v))
    exact (G'.fibre _ _).2 ⟨t, by rw [← hf, ht]⟩
  refine ⟨fun g => G'.q (H (Function.surjInv G.surjective g)), ?_, h1⟩
  refine (G.isSubmersion_q.contMDiff_comp_iff G.surjective le_rfl).1 ?_
  exact (G'.contMDiff_q.comp hH).congr h1

theorem exists_induced_diffeomorph (G : GeodesicSpace N x₀) (G' : GeodesicSpace N' x₀')
    (H : UnitBundle d (UniversalCover x₀) ≃ₘ^∞⟮𝓡 (2 * d + 1), 𝓡 (2 * d + 1)⟯
      UnitBundle d (UniversalCover x₀'))
    (hf : ∀ t v, H (geodesicFlow d _ t v) = geodesicFlow d _ t (H v)) :
    ∃ k : G ≃ₘ^∞⟮𝓡 (2 * d), 𝓡 (2 * d)⟯ G', ∀ v, k (G.q v) = G'.q (H v) := by
  have hf' : ∀ t v, H.symm (geodesicFlow d _ t v) = geodesicFlow d _ t (H.symm v) := fun t v => by
    refine H.toEquiv.injective ?_
    change H (H.symm _) = H _
    rw [hf, H.apply_symm_apply, H.apply_symm_apply]
  obtain ⟨k, hk, h1⟩ := G.exists_induced G' H.contMDiff hf
  obtain ⟨l, hl, h2⟩ := G'.exists_induced G H.symm.contMDiff hf'
  refine ⟨⟨⟨k, l, fun g => ?_, fun g => ?_⟩, hk, hl⟩, h1⟩
  · obtain ⟨v, rfl⟩ := G.surjective g
    rw [h1, h2, H.symm_apply_apply]
  · obtain ⟨v, rfl⟩ := G'.surjective g
    rw [h2, h1, H.apply_symm_apply]

/-- The induced map preserves the reduced symplectic form. -/
theorem mpullback_form (G : GeodesicSpace N x₀) (G' : GeodesicSpace N' x₀')
    (H : UnitBundle d (UniversalCover x₀) ≃ₘ^∞⟮𝓡 (2 * d + 1), 𝓡 (2 * d + 1)⟯
      UnitBundle d (UniversalCover x₀'))
    (hα : SmoothForm.mpullback H H.contMDiff (canonicalForm d (UniversalCover x₀')) =
      canonicalForm d (UniversalCover x₀))
    (k : G ≃ₘ^∞⟮𝓡 (2 * d), 𝓡 (2 * d)⟯ G') (hk : ∀ v, k (G.q v) = G'.q (H v)) :
    SmoothForm.mpullback k k.contMDiff G'.form = G.form := by
  have h1 := SmoothForm.mpullback_comp (F := ℝ) (k := 2) G.q k G.contMDiff_q k.contMDiff
  have h2 := SmoothForm.mpullback_comp (F := ℝ) (k := 2) H G'.q H.contMDiff G'.contMDiff_q
  have h3 : k ∘ G.q = G'.q ∘ H := funext hk
  have h4 : SmoothForm.mpullback G.q G.contMDiff_q
      (SmoothForm.mpullback k k.contMDiff G'.form) =
          SmoothForm.mpullback G.q G.contMDiff_q G.form := by
    rw [G.pullback_form, ← hα, SmoothForm.mextDerivₗ_mpullback, ← G'.pullback_form,
      ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← h1, ← h2]
    simp only [h3]
  apply Subtype.ext
  funext g
  obtain ⟨v, rfl⟩ := G.surjective g
  ext w
  choose w' hw' using fun i => G.submersion v (w i)
  have h5 := DFunLike.congr_fun (congrFun (congrArg Subtype.val h4) v) w'
  simp only [SmoothForm.coe_mpullback, mpullback_apply] at h5 ⊢
  simpa only [hw'] using h5

/-- The induced map carries the Liouville current to the Liouville current. -/
theorem map_current (G : GeodesicSpace N x₀) (G' : GeodesicSpace N' x₀')
    (k : G ≃ₘ^∞⟮𝓡 (2 * d), 𝓡 (2 * d)⟯ G')
    (hk : SmoothForm.mpullback k k.contMDiff G'.form = G.form) :
    @Measure.map G G' (borel G) (borel G') k G.current = G'.current := by
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace G' := borel G'
  have : BorelSpace G' := ⟨rfl⟩
  have h0 := congrArg Subtype.val hk
  rw [SmoothForm.coe_mpullback] at h0
  have h1 := k.toHomeomorph.measurePreserving_liouvilleMeasure (n := d) (σ := G.form) (τ := G'.form)
    (k.contMDiff.mdifferentiable (by simp)) h0
  exact h1.map_eq

end GeodesicSpace

/-- A continuous map between the unit bundles of the universal covers takes the unit covectors over
a ball to unit covectors over a ball. -/
theorem exists_bound_on_ball
    {H : UnitBundle d (UniversalCover x₀) → UnitBundle d (UniversalCover x₀')} (hH : Continuous H)
    (z : UniversalCover x₀) (z' : UniversalCover x₀') (R : NNReal) :
    ∃ C : NNReal, ∀ w : UnitBundle d (UniversalCover x₀),
      Manifold.riemannianEDist (𝓡 (d + 1)) z w.foot ≤ R →
      Manifold.riemannianEDist (𝓡 (d + 1)) z' (H w).foot ≤ C := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := UniversalCover x₀) (𝓡 (d + 1))
  have := Manifold.locallyCompact_of_finiteDimensional (M := UniversalCover x₀') (𝓡 (d + 1))
  have := Manifold.locallyCompact_of_finiteDimensional (M := N) (𝓡 (d + 1))
  let : MetricSpace N := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 (d + 1)) N
  let : MetricSpace (UniversalCover x₀) :=
    TauCeti.MetricSpace.ofRiemannianMetric (𝓡 (d + 1)) (UniversalCover x₀)
  let : MetricSpace (UniversalCover x₀') :=
    TauCeti.MetricSpace.ofRiemannianMetric (𝓡 (d + 1)) (UniversalCover x₀')
  have hp := UniversalCover.isLocalRiemannianIsometry_proj (I := 𝓡 (d + 1)) x₀
  have : CompleteSpace (UniversalCover x₀) :=
    hp.completeSpace_of_isCoveringMap (UniversalCover.isCoveringMap x₀)
  have : ProperSpace (UniversalCover x₀) :=
    TauCeti.Manifold.properSpace_of_completeSpace (𝓡 (d + 1))
  have h1 := CotangentBundle.isCompact_cosphereBundle_inter_preimage_proj (I := 𝓡 (d + 1))
    (isCompact_closedBall z (R : ℝ))
  have h2 : IsCompact {w : UnitBundle d (UniversalCover x₀) | dist z w.foot ≤ R} := by
    have h3 : Topology.IsInducing
        (UnitBundle.val : UnitBundle d (UniversalCover x₀) → CotangentBundle (𝓡 (d + 1)) _) :=
      Topology.IsInducing.subtypeVal
    refine ((h3.isCompact_preimage_iff ?_).2 h1).of_isClosed_subset
      (isClosed_le (continuous_const.dist UnitBundle.continuous_foot) continuous_const) ?_
    · exact fun y hy => ⟨⟨y, hy.1⟩, rfl⟩
    · exact fun w hw => ⟨Subtype.property w, Metric.mem_closedBall'.2 hw⟩
  have h5 : Continuous fun w => dist z' (H w).foot :=
    continuous_const.dist (UnitBundle.continuous_foot.comp hH)
  obtain ⟨C, hC⟩ := h2.bddAbove_image h5.continuousOn
  refine ⟨C.toNNReal, fun w hw => ?_⟩
  rw [← IsRiemannianManifold.out (I := 𝓡 (d + 1)), edist_dist] at hw ⊢
  refine ENNReal.ofReal_le_ofReal (hC ⟨w, ?_, rfl⟩)
  exact (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).1 hw

/-- An equivariant conjugacy with the same time takes each oriented geodesic to the one with the
corresponding end points. -/
theorem hasImageEndpoints_of_conjugacy (hN' : N'.NegativelyCurved)
    {Ψ : FundamentalGroup N x₀ ≃* FundamentalGroup N' x₀'}
    {H : UnitBundle d (UniversalCover x₀) → UnitBundle d (UniversalCover x₀')} (hH : Continuous H)
    (he : ∀ γ v, H (unitDeck γ v) = unitDeck (Ψ γ) (H v))
    (hf : ∀ t v, H (geodesicFlow d _ t v) = geodesicFlow d _ t (H v))
    {v : UnitBundle d (UniversalCover x₀)} {v' : UnitBundle d (UniversalCover x₀')}
    (hv : ∃ s, geodesicFlow d _ s (H v) = v') : HasImageEndpoints Ψ v v' := by
  intro z z' R
  obtain ⟨s, rfl⟩ := hv
  obtain ⟨C, hC⟩ := exists_bound_on_ball hH z z' R
  have near : ∀ γ t, Manifold.riemannianEDist (𝓡 (d + 1)) (γ • z) (geodesicFlow d _ t v).foot ≤ R →
      Manifold.riemannianEDist (𝓡 (d + 1)) (Ψ γ • z') (geodesicFlow d _ t (H v)).foot ≤ C := by
    intro γ t h
    have h1 := (isLocalRiemannianIsometry_smul γ⁻¹).riemannianEDist_le (γ • z)
      (geodesicFlow d _ t v).foot
    simp only [inv_smul_smul, ← foot_unitDeck] at h1
    have h2 := (isLocalRiemannianIsometry_smul (Ψ γ)).riemannianEDist_le z'
      (H (unitDeck γ⁻¹ (geodesicFlow d _ t v))).foot
    simp only [← foot_unitDeck, ← he, ← unitDeck_mul, mul_inv_cancel, unitDeck_one, hf] at h2
    exact h2.trans (hC _ (h1.trans h))
  have key : ∀ γ t s',
      Manifold.riemannianEDist (𝓡 (d + 1)) (γ • z) (geodesicFlow d _ t v).foot ≤ R →
      Manifold.riemannianEDist (𝓡 (d + 1)) (Ψ γ • z')
        (geodesicFlow d _ s' (geodesicFlow d _ s (H v))).foot ≤
          C + ENNReal.ofReal |t - (s' + s)| := by
    intro γ t s' h
    refine (Manifold.riemannianEDist_triangle (y := (geodesicFlow d _ t (H v)).foot)).trans ?_
    refine add_le_add (near γ t h) ?_
    rw [← geodesicFlow_add, riemannianEDist_foot_flow hN' x₀']
  refine ⟨C + Real.toNNReal |s|, fun γ => ⟨fun t ht h => ?_, fun t ht h => ?_⟩⟩
  · refine ⟨max (t - s) 0, le_max_right _ _, (key γ t _ h).trans ?_⟩
    rw [ENNReal.coe_add]
    refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
    rcases le_total (t - s) 0 with h | h
    · rw [max_eq_right h, zero_add, abs_of_nonpos h]
      exact (by linarith : -(t - s) ≤ s).trans (le_abs_self s)
    · rw [max_eq_left h, sub_add_cancel, sub_self, abs_zero]
      exact abs_nonneg s
  · refine ⟨min (t - s) 0, min_le_right _ _, (key γ t _ h).trans ?_⟩
    rw [ENNReal.coe_add]
    refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
    rcases le_total (t - s) 0 with h | h
    · rw [min_eq_left h, sub_add_cancel, sub_self, abs_zero]
      exact abs_nonneg s
    · rw [min_eq_right h, zero_add, abs_of_nonneg h]
      exact (by linarith : t - s ≤ -s).trans (neg_le_abs s)

end ContactRigidity
