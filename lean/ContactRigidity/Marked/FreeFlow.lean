-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Marked.Basic
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.GeodesicSpray
public import TauCeti.Geometry.Manifold.Riemannian.Covering.CartanHadamard
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.ArcLength
public import TauCeti.Geometry.Manifold.Riemannian.Distance

/-!
# The geodesic flow of the universal cover in negative curvature

The foot point of an orbit of the geodesic flow is a geodesic with unit speed. In a complete simply
connected manifold of nonpositive curvature every geodesic segment is minimizing. So the distance of
the foot points of `g^s v` and `g^t v` is `|s - t|`. In particular the flow is free, and the time
between two points of one orbit is a continuous function of the two points.
-/

@[expose] public section

open scoped Manifold ContDiff Topology TauCeti
open TauCeti Bundle Module Set MeasureTheory

namespace ContactRigidity

noncomputable section

universe u

section General

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model (d + 1)) M]
  [IsManifold (𝓡 (d + 1)) ∞ M] [RiemannianBundle (fun x : M => TangentSpace (𝓡 (d + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡 (d + 1)) ∞ (Model (d + 1))
    (fun x : M => TangentSpace (𝓡 (d + 1)) x)]

theorem UnitBundle.continuous_foot : Continuous (UnitBundle.foot (d := d) (M := M)) :=
  (FiberBundle.continuous_proj (Model (d + 1) →L[ℝ] ℝ)
    (fun x : M => TangentSpace (𝓡 (d + 1)) x →L[ℝ] ℝ)).comp
      (UnitBundle.contMDiff_val d M).continuous

omit [IsManifold (𝓡 (d + 1)) ∞ M] [IsContMDiffRiemannianBundle (𝓡 (d + 1)) ∞ (Model (d + 1))
    (fun x : M => TangentSpace (𝓡 (d + 1)) x)] in
theorem UnitBundle.norm_val (v : UnitBundle d M) : ‖v.val.snd‖ = 1 :=
  CotangentBundle.mem_cosphereBundle.1 (Subtype.property v)

/-- The Reeb field of the canonical form is the Hamiltonian field of the kinetic energy. -/
theorem mfderiv_val_reeb (v : UnitBundle d M) :
    mfderiv (𝓡 (2 * d + 1)) ((𝓡 (d + 1)).prod 𝓘(ℝ, Model (d + 1) →L[ℝ] ℝ)) UnitBundle.val v
        ((canonicalForm d M).reebVectorField v) =
      (CotangentBundle.symplecticForm (𝓡 (d + 1)) M).hamiltonianVectorField
        (CotangentBundle.kineticEnergy (𝓡 (d + 1)) M) v.val := by
  have h0 := CotangentBundle.mfderiv_coe_reebVectorField_cosphereBundle (I := 𝓡 (d + 1)) (M := M)
    (unitDiffeomorph d M v)
  have hc := CotangentBundle.isContactForm_mpullback_liouvilleForm_cosphereBundle
    (I := 𝓡 (d + 1)) (M := M)
  have h1 := hc.mfderiv_reebVectorField_mpullback (unitDiffeomorph d M)
    (unitDiffeomorph d M).contMDiff
    (fun v => ((unitDiffeomorph d M).isLocalDiffeomorph.isInvertible_mfderiv (by simp) v).bijective)
    v
  rw [← canonicalForm_eq] at h1
  rw [← h1, coe_unitDiffeomorph] at h0
  rw [← h0]
  have h2 : (UnitBundle.val : UnitBundle d M → _) =
      (Subtype.val : CotangentBundle.cosphereBundle (𝓡 (d + 1)) M → _) ∘ unitDiffeomorph d M :=
    (funext (coe_unitDiffeomorph d M)).symm
  have h3 := mfderiv_comp v
    (CotangentBundle.isSmoothEmbedding_coe_cosphereBundle.contMDiff.mdifferentiable (by simp)
      (unitDiffeomorph d M v)) ((unitDiffeomorph d M).contMDiff.mdifferentiable (by simp) v)
  rw [← h2] at h3
  rw [h3]
  rfl

theorem isMIntegralCurveOn_val {c : ℝ → UnitBundle d M}
    (hc : IsMIntegralCurve c (canonicalForm d M).reebVectorField) :
    IsMIntegralCurveOn (UnitBundle.val ∘ c)
      ((CotangentBundle.symplecticForm (𝓡 (d + 1)) M).hamiltonianVectorField
        (CotangentBundle.kineticEnergy (𝓡 (d + 1)) M)) univ :=
  IsMIntegralCurveOn.map_of_mfderiv_eq
    (fun t _ => (UnitBundle.contMDiff_val d M).mdifferentiable (by simp) (c t))
    (fun t _ => mfderiv_val_reeb (c t)) (hc.isMIntegralCurveOn univ)

variable (d M) in
theorem isContMDiffRiemannianBundle_one : IsContMDiffRiemannianBundle (𝓡 (d + 1)) 1 (Model (d + 1))
    (fun x : M => TangentSpace (𝓡 (d + 1)) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

attribute [local instance] isContMDiffRiemannianBundle_one

/-- The foot point of an integral curve of the Reeb field is a geodesic. -/
theorem isGeodesicCurve_foot {c : ℝ → UnitBundle d M}
    (hc : IsMIntegralCurve c (canonicalForm d M).reebVectorField) :
    TauCeti.Manifold.IsGeodesicCurve (𝓡 (d + 1)) (fun t => (c t).foot) := by
  have h1 := isMIntegralCurveOn_val hc
  exact TauCeti.Manifold.isGeodesicCurveOn_univ.1
    (isGeodesicCurveOn_proj_of_isMIntegralCurveOn_kineticEnergy uniqueDiffOn_univ h1)

/-- The foot point of an integral curve of the Reeb field has unit speed. -/
theorem norm_curveVelocity_foot {c : ℝ → UnitBundle d M}
    (hc : IsMIntegralCurve c (canonicalForm d M).reebVectorField) (t : ℝ) :
    ‖TauCeti.Manifold.curveVelocity (𝓡 (d + 1)) (fun t => (c t).foot) t‖ = 1 := by
  have h1 := isMIntegralCurveOn_val hc
  have h2 := eq_legendreMap_curveVelocityLiftWithin_of_isMIntegralCurveOn_kineticEnergy
    uniqueDiffWithinAt_univ h1 (mem_univ t)
  have h3 := (c t).norm_val
  have h4 : ‖((UnitBundle.val ∘ c) t).snd‖ = 1 := h3
  rw [h2, norm_legendreMap_mechanicalLagrangian_ofRiemannianBundle_snd] at h4
  rw [TauCeti.Manifold.curveVelocityLiftWithin_apply,
    TauCeti.Manifold.curveVelocityWithin_univ] at h4
  exact h4

end General

section Cover

variable {d : ℕ} {N : ClosedManifold.{u} d}

theorem isMIntegralCurve_geodesicFlow (x₀ : N) (v : UnitBundle d (UniversalCover x₀)) :
    IsMIntegralCurve (fun t => geodesicFlow d _ t v)
      (canonicalForm d (UniversalCover x₀)).reebVectorField := by
  have h1 := (isSmoothFlow_coverFlow N x₀).integral v
  simpa only [coverFlow_apply] using h1

theorem geodesicFlow_zero (x₀ : N) (v : UnitBundle d (UniversalCover x₀)) :
    geodesicFlow d _ 0 v = v := by
  rw [← coverFlow_apply, Flow.map_zero_apply]

theorem geodesicFlow_add (x₀ : N) (s t : ℝ) (v : UnitBundle d (UniversalCover x₀)) :
    geodesicFlow d _ (s + t) v = geodesicFlow d _ s (geodesicFlow d _ t v) := by
  simp only [← coverFlow_apply, Flow.map_add]

theorem continuous_geodesicFlow (x₀ : N) :
    Continuous fun p : ℝ × UnitBundle d (UniversalCover x₀) => geodesicFlow d _ p.1 p.2 := by
  have h1 := (isSmoothFlow_coverFlow N x₀).smooth.continuous
  simpa only [coverFlow_apply] using h1

/-- The universal cover has nonpositive sectional curvature. -/
theorem sectionalCurvature_cover_nonpos (hN : N.NegativelyCurved) (x₀ : N) (z : UniversalCover x₀)
    (v w : TangentSpace (𝓡 (d + 1)) z) (h : LinearIndependent ℝ ![v, w]) :
    (CovariantDerivative.leviCivitaConnection (𝓡 (d + 1)) (UniversalCover x₀)).sectionalCurvature
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 (d + 1))) z v w ≤ 0 := by
  have h1 := UniversalCover.isLocalRiemannianIsometry_proj (I := 𝓡 (d + 1)) x₀
  rw [← h1.sectionalCurvature_mfderiv]
  refine (hN _ _ _ ?_).le
  have h2 := h.map' (mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) (UniversalCover.proj : UniversalCover x₀ → N)
    z).toLinearMap (LinearMap.ker_eq_bot.2 (h1.isInvertible_mfderiv z).injective)
  convert h2 using 1
  ext i
  fin_cases i <;> rfl

theorem riemannianEDist_foot_flow_of_le (hN : N.NegativelyCurved) (x₀ : N)
    (v : UnitBundle d (UniversalCover x₀)) {s t : ℝ} (hst : s ≤ t) :
    Manifold.riemannianEDist (𝓡 (d + 1)) (geodesicFlow d _ s v).foot (geodesicFlow d _ t v).foot =
      ENNReal.ofReal (t - s) := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := UniversalCover x₀) (𝓡 (d + 1))
  have := Manifold.locallyCompact_of_finiteDimensional (M := N) (𝓡 (d + 1))
  let : MetricSpace N := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 (d + 1)) N
  let : MetricSpace (UniversalCover x₀) :=
    TauCeti.MetricSpace.ofRiemannianMetric (𝓡 (d + 1)) (UniversalCover x₀)
  have : CompleteSpace (UniversalCover x₀) :=
    (UniversalCover.isLocalRiemannianIsometry_proj
        (I := 𝓡 (d + 1)) x₀).completeSpace_of_isCoveringMap
      (UniversalCover.isCoveringMap x₀)
  have h1 := isMIntegralCurve_geodesicFlow x₀ v
  have h2 := TauCeti.Manifold.cartanHadamard_pathELength_eq_edist_of_le (I := 𝓡 (d + 1))
    (sectionalCurvature_cover_nonpos hN x₀)
    (TauCeti.Manifold.isGeodesicCurveOn_univ.2 (isGeodesicCurve_foot h1)) (subset_univ _) hst
  rw [TauCeti.Manifold.pathELength_eq_of_norm_curveVelocity_eq_one
    (γ := fun r => (geodesicFlow d (UniversalCover x₀) r v).foot)
    fun r _ => norm_curveVelocity_foot h1 r, IsRiemannianManifold.out (I := 𝓡 (d + 1))] at h2
  exact h2.symm

/-- The foot points of `g^s v` and `g^t v` have distance `|s - t|`. -/
theorem riemannianEDist_foot_flow {d : ℕ} {N : ClosedManifold.{u} d} (hN : N.NegativelyCurved)
    (x₀ : N)
    (v : UnitBundle d (UniversalCover x₀)) (s t : ℝ) :
    Manifold.riemannianEDist (𝓡 (d + 1)) (geodesicFlow d _ s v).foot (geodesicFlow d _ t v).foot =
      ENNReal.ofReal |s - t| := by
  rcases le_total s t with h | h
  · rw [riemannianEDist_foot_flow_of_le hN x₀ v h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
  · rw [Manifold.riemannianEDist_comm, riemannianEDist_foot_flow_of_le hN x₀ v h,
      abs_of_nonneg (sub_nonneg.2 h)]

/-- The geodesic flow of the universal cover has no periodic points. -/
theorem geodesicFlow_free {d : ℕ} {N : ClosedManifold.{u} d} (hN : N.NegativelyCurved) (x₀ : N)
    {v : UnitBundle d (UniversalCover x₀)} {t : ℝ} (h : geodesicFlow d _ t v = v) : t = 0 := by
  have h1 := riemannianEDist_foot_flow hN x₀ v t 0
  rw [h, geodesicFlow_zero, Manifold.riemannianEDist_self, sub_zero] at h1
  exact abs_nonpos_iff.1 (ENNReal.ofReal_eq_zero.1 h1.symm)

/-- The distance of the foot points as a continuous real function. -/
theorem exists_continuous_foot_dist (x₀ : N) :
    ∃ D : UnitBundle d (UniversalCover x₀) → UnitBundle d (UniversalCover x₀) → ℝ,
      Continuous (Function.uncurry D) ∧ ∀ v w, Manifold.riemannianEDist (𝓡 (d + 1)) v.foot w.foot =
        ENNReal.ofReal (D v w) ∧ 0 ≤ D v w := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := UniversalCover x₀) (𝓡 (d + 1))
  let : MetricSpace (UniversalCover x₀) :=
    TauCeti.MetricSpace.ofRiemannianMetric (𝓡 (d + 1)) (UniversalCover x₀)
  refine ⟨fun v w => dist v.foot w.foot, ?_, fun v w => ⟨?_, dist_nonneg⟩⟩
  · exact (UnitBundle.continuous_foot.comp continuous_fst).dist
      (UnitBundle.continuous_foot.comp continuous_snd)
  · rw [← edist_dist, IsRiemannianManifold.out (I := 𝓡 (d + 1))]

/-- For points `v` and `g^t v` of one orbit, `|t|` is a continuous function of the two points. -/
theorem exists_continuous_abs_time (hN : N.NegativelyCurved) (x₀ : N) :
    ∃ D : UnitBundle d (UniversalCover x₀) → UnitBundle d (UniversalCover x₀) → ℝ,
      Continuous (Function.uncurry D) ∧ ∀ t v, D (geodesicFlow d _ t v) v = |t| := by
  obtain ⟨D, hD, h1⟩ := exists_continuous_foot_dist x₀
  refine ⟨D, hD, fun t v => ?_⟩
  have h2 := riemannianEDist_foot_flow hN x₀ v t 0
  rw [geodesicFlow_zero, sub_zero, (h1 _ _).1] at h2
  exact (ENNReal.ofReal_eq_ofReal_iff (h1 _ _).2 (abs_nonneg t)).1 h2

/-- The time between two points of one orbit depends continuously on the points. -/
theorem exists_continuous_time {d : ℕ} {N : ClosedManifold.{u} d} (hN : N.NegativelyCurved) (x₀ : N)
    {P : Type*} [TopologicalSpace P] {y z : P → UnitBundle d (UniversalCover x₀)}
        (hy : Continuous y)
    (hz : Continuous z) {s : P → ℝ} (hs : ∀ p, geodesicFlow d _ (s p) (y p) = z p) :
    Continuous s := by
  obtain ⟨D, hD, h1⟩ := exists_continuous_abs_time hN x₀
  rw [continuous_iff_continuousAt]
  intro p₀
  have h2 : ∀ p, D (z p) (geodesicFlow d _ (s p₀) (y p)) = |s p - s p₀| := by
    intro p
    rw [← hs p, ← h1 (s p - s p₀) (geodesicFlow d _ (s p₀) (y p)), ← geodesicFlow_add,
      sub_add_cancel]
  have h3 : Continuous fun p => D (z p) (geodesicFlow d _ (s p₀) (y p)) :=
    hD.comp (hz.prodMk ((continuous_geodesicFlow x₀).comp (continuous_const.prodMk hy)))
  simp only [h2] at h3
  have h4 := h3.tendsto p₀
  rw [sub_self, abs_zero] at h4
  exact tendsto_iff_dist_tendsto_zero.2 h4

end Cover

end

end ContactRigidity
