-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Marked.FreeFlow
public import TauCeti.Geometry.Manifold.GroupAction.Quotient
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Submersion
public import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph

/-!
# The space of oriented geodesics

In negative curvature the geodesic flow of the universal cover is a free and proper action of `ℝ` on
the unit bundle. So the set of orbits is a smooth manifold of dimension `2d`, and the projection is
a surjective submersion. The exterior derivative of the canonical form is invariant under the flow
and vanishes on the generator, which spans the kernel of the derivative of the projection. So it is
the pullback of a two-form on the quotient.
-/

@[expose] public section

open scoped Manifold ContDiff Topology TauCeti
open TauCeti Bundle Module Set MeasureTheory Filter

namespace ContactRigidity

noncomputable section

universe u

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {Q : Type*} [TopologicalSpace Q] [ChartedSpace H' Q]

/-- The derivative of a map that is constant along an integral curve vanishes on the vector
field. -/
theorem mfderiv_eq_zero_of_const {V : (x : X) → TangentSpace I x} {c : ℝ → X}
    (hc : IsMIntegralCurve c V) {f : X → Q} {t : ℝ} (hf : MDifferentiableAt I J f (c t)) {b : Q}
    (h : ∀ s, f (c s) = b) : mfderiv I J f (c t) (V (c t)) = 0 := by
  have h1 := hf.hasMFDerivAt.comp t (hc t)
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) J (f ∘ c) t (0 : ℝ →L[ℝ] E') := by
    rw [show f ∘ c = fun _ => b from funext h]
    exact hasMFDerivAt_const b t
  have h3 := congrArg (fun L : ℝ →L[ℝ] E' => L 1) (hasMFDerivAt_unique h1 h2)
  have h4 : (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (V (c t))) 1 = V (c t) := by simp
  rw [← h4]
  exact h3

/-- A manifold modelled on a space of dimension `m` is a manifold modelled on `ℝᵐ`. -/
theorem exists_euclidean_model (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Q : Type*) [TopologicalSpace Q] [ChartedSpace E Q]
    [IsManifold 𝓘(ℝ, E) ∞ Q] {m : ℕ} (hm : finrank ℝ E = m) :
    ∃ cs : ChartedSpace (Model m) Q, letI := cs
      IsManifold (𝓡 m) ∞ Q ∧ Nonempty (Q ≃ₘ^∞⟮𝓡 m, 𝓘(ℝ, E)⟯ Q) := by
  let e : E ≃L[ℝ] Model m :=
      ContinuousLinearEquiv.ofFinrankEq (by rw [hm, finrank_euclideanSpace_fin])
  exact ⟨e.toDiffeomorph.toHomeomorph.chartedSpaceComp Q,
    e.toDiffeomorph.isManifold_chartedSpaceComp Q, ⟨e.toDiffeomorph.chartedSpaceCompDiffeomorph Q⟩⟩

end General

variable {d : ℕ} {N : ClosedManifold.{u} d}

/-- The geodesic flow as an action of `ℝ`. -/
@[reducible] def flowAction (N : ClosedManifold.{u} d) (x₀ : N) :
    AddAction ℝ (UnitBundle d (UniversalCover x₀)) where
  vadd t v := geodesicFlow d _ t v
  zero_vadd v := geodesicFlow_zero x₀ v
  add_vadd s t v := geodesicFlow_add x₀ s t v

/-- The action of `ℝ` by the geodesic flow is proper. -/
theorem properVAdd_flowAction (hN : N.NegativelyCurved) (x₀ : N) :
    letI := flowAction N x₀
    ProperVAdd ℝ (UnitBundle d (UniversalCover x₀)) := by
  let := flowAction N x₀
  have hcont : Continuous fun p : ℝ × UnitBundle d (UniversalCover x₀) => p.1 +ᵥ p.2 :=
    continuous_geodesicFlow x₀
  have : ContinuousVAdd ℝ (UnitBundle d (UniversalCover x₀)) := ⟨hcont⟩
  obtain ⟨D, hD, h1⟩ := exists_continuous_abs_time hN x₀
  refine properVAdd_iff_continuousVAdd_ultrafilter_tendsto.2 ⟨inferInstance, fun U v w hU => ?_⟩
  have h2 : Tendsto (fun p : ℝ × UnitBundle d (UniversalCover x₀) => |p.1|) U (𝓝 (D v w)) := by
    have h3 := (hD.tendsto (v, w)).comp hU
    refine h3.congr fun p => ?_
    exact h1 p.1 p.2
  have h4 : ∀ᶠ t in (U.map Prod.fst : Filter ℝ), t ∈ Icc (-(D v w + 1)) (D v w + 1) := by
    refine (h2.eventually (gt_mem_nhds (lt_add_one _))).mono fun p hp => ?_
    exact abs_le.1 (le_of_lt hp)
  obtain ⟨t, -, ht⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map Prod.fst) (le_principal_iff.2 h4)
  refine ⟨t, ?_, ht⟩
  have h5 : Tendsto (fun p : ℝ × UnitBundle d (UniversalCover x₀) => p.2) U (𝓝 w) :=
    (continuous_snd.tendsto _).comp hU
  have h6 : Tendsto (fun p : ℝ × UnitBundle d (UniversalCover x₀) => p.1 +ᵥ p.2) U (𝓝 (t +ᵥ w)) :=
    (hcont.tendsto (t, w)).comp (Tendsto.prodMk_nhds ht h5)
  exact tendsto_nhds_unique h6 ((continuous_fst.tendsto _).comp hU)

theorem contMDiff_geodesicFlow (x₀ : N) (t : ℝ) : ContMDiff (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) ∞
    (geodesicFlow d (UniversalCover x₀) t) := by
  have h1 := (isSmoothFlow_coverFlow N x₀).smooth.comp
    ((contMDiff_const (c := t)).prodMk contMDiff_id)
  refine h1.congr fun v => ?_
  exact (coverFlow_apply N x₀ t v).symm

/-- The geodesic flow preserves the canonical form. -/
theorem mpullback_geodesicFlow (x₀ : N) (t : ℝ) :
    SmoothForm.mpullback (geodesicFlow d (UniversalCover x₀) t) (contMDiff_geodesicFlow x₀ t)
      (canonicalForm d (UniversalCover x₀)) = canonicalForm d (UniversalCover x₀) := by
  refine Subtype.ext (funext fun v => ?_)
  rw [SmoothForm.coe_mpullback]
  exact (isContactForm_canonicalForm d (UniversalCover x₀)).mpullback_flowOf_reebVectorField_apply
    ((isComplete_cover N x₀).mem_flowDomain t v)

/-- The exterior derivative of the canonical form descends along every submersion onto a manifold of
dimension `2d` whose fibres are the orbits of the geodesic flow. -/
theorem isBasic_mextDeriv_canonicalForm (x₀ : N) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q]
    [IsManifold 𝓘(ℝ, E) ∞ Q] (hE : finrank ℝ E = 2 * d) {q : UnitBundle d (UniversalCover x₀) → Q}
    (hq : ContMDiff (𝓡 (2 * d + 1)) 𝓘(ℝ, E) ∞ q)
    (hs : ∀ v, Function.Surjective (mfderiv (𝓡 (2 * d + 1)) 𝓘(ℝ, E) q v))
    (hf : ∀ v w, q v = q w ↔ ∃ t, geodesicFlow d (UniversalCover x₀) t v = w) :
    RoughForm.IsBasic (V := ℝ) 𝓘(ℝ, E) q
      (mextDerivₗ (𝓡 (2 * d + 1)) 1 (canonicalForm d (UniversalCover x₀))).val := by
  have hα := isContactForm_canonicalForm d (UniversalCover x₀)
  have hinv : ∀ t v, q (geodesicFlow d _ t v) = q v := fun t v => ((hf _ _).2 ⟨t, rfl⟩).symm
  refine RoughForm.isBasic_of_mpullback_eq (σ := fun t => geodesicFlow d (UniversalCover x₀) t)
    (hq.mdifferentiable (by simp))
        (fun t => (contMDiff_geodesicFlow x₀ t).mdifferentiable (by simp))
    (fun t => funext (hinv t)) (fun v w h => .inr ((hf v w).1 h)) (fun v z j hz => ?_) fun t => ?_
  · -- The kernel of the derivative of `q` is the line of the Reeb field.
    set R := (canonicalForm d (UniversalCover x₀)).reebVectorField v with hR
    have h1 : mfderiv (𝓡 (2 * d + 1)) 𝓘(ℝ, E) q v R = 0 := by
      have h2 := mfderiv_eq_zero_of_const (J := 𝓘(ℝ, E)) (isMIntegralCurve_geodesicFlow x₀ v)
          (t := 0)
        (hq.mdifferentiable (by simp) _) (fun s => hinv s v)
      rwa [geodesicFlow_zero] at h2
    have h3 : finrank ℝ (mfderiv (𝓡 (2 * d + 1)) 𝓘(ℝ, E) q v).toLinearMap.ker = 1 := by
      have h4 := (mfderiv (𝓡 (2 * d + 1)) 𝓘(ℝ, E) q v).toLinearMap.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.2 (hs v), finrank_top] at h4
      have h5 : finrank ℝ (TangentSpace 𝓘(ℝ, E) (q v)) = 2 * d := hE
      have h6 : finrank ℝ (TangentSpace (𝓡 (2 * d + 1)) v) = 2 * d + 1 := finrank_euclideanSpace_fin
      omega
    obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨R, h1⟩ :
      (mfderiv (𝓡 (2 * d + 1)) 𝓘(ℝ, E) q v).toLinearMap.ker)
      (fun h => hα.reebVectorField_ne_zero v (congrArg Subtype.val h))).1 h3 ⟨z j, hz⟩
    have h7 : z j = a • R := (congrArg Subtype.val ha).symm
    have hv : z = ![z 0, z 1] := (FinVec.etaExpand_eq z).symm
    have key : ∀ w, (mextDerivₗ (𝓡 (2 * d + 1)) 1 (canonicalForm d (UniversalCover x₀))).eval₂ v
        (a • R) w = 0 := by
      intro w
      rw [SmoothBundleForm.eval₂_apply, mextDerivₗ_apply]
      refine ((mextDeriv (canonicalForm d (UniversalCover x₀)).val v).map_vecCons_smul
        ![w] a R).trans ?_
      exact (congrArg (a • ·) (hα.mextDeriv_reebVectorField_left v w)).trans (smul_zero a)
    rw [hv, ← SmoothBundleForm.eval₂_apply]
    obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · rw [h7, key]
    · rw [SmoothBundleForm.eval₂_swap, h7, key, neg_zero]
  · have h8 := congrArg Subtype.val (SmoothForm.mextDerivₗ_mpullback
      (geodesicFlow d (UniversalCover x₀) t) (contMDiff_geodesicFlow x₀ t) 1
      (canonicalForm d (UniversalCover x₀)))
    rw [mpullback_geodesicFlow, SmoothForm.coe_mpullback] at h8
    exact h8.symm

/-- The space of oriented geodesics of the universal cover of a negatively curved closed manifold
exists. -/
theorem nonempty_geodesicSpace {d : ℕ} (_hd : 1 ≤ d) {N : ClosedManifold.{u} d}
    (hN : N.NegativelyCurved) (x₀ : N) : Nonempty (GeodesicSpace N x₀) := by
  let := flowAction N x₀
  have := properVAdd_flowAction hN x₀
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (2 * d + 1))) (𝓡 (2 * d + 1)) ∞
      (fun p : ℝ × UnitBundle d (UniversalCover x₀) => p.1 +ᵥ p.2) :=
    (isSmoothFlow_coverFlow N x₀).smooth.congr fun p => (coverFlow_apply N x₀ p.1 p.2).symm
  obtain ⟨cs, hm, hsub⟩ := ProperVAdd.exists_orbitRelQuotient_isSubmersion 𝓘(ℝ, ℝ) (𝓡 (2 * d + 1))
    h1 (fun t v h => geodesicFlow_free hN x₀ h)
  have hdim : finrank ℝ (ProperSMul.QuotientModelSpace ℝ (Model (2 * d + 1))) = 2 * d := by
    rw [ProperSMul.finrank_quotientModelSpace, finrank_euclideanSpace_fin, finrank_self]
    rfl
  set p : UnitBundle d (UniversalCover x₀) →
    AddAction.orbitRel.Quotient ℝ (UnitBundle d (UniversalCover x₀)) := Quotient.mk _ with hpq
  have hsurj : Function.Surjective p := Quotient.mk_surjective
  have hfib : ∀ v w, p v = p w ↔ ∃ t, geodesicFlow d (UniversalCover x₀) t v = w := by
    intro v w
    rw [eq_comm, hpq, Quotient.eq]
    exact AddAction.orbitRel_apply.trans AddAction.mem_orbit_iff
  have hs := hsub.surjective_mfderiv (by simp)
  let β := SmoothForm.descendedForm hsub hsurj
    (mextDerivₗ (𝓡 (2 * d + 1)) 1 (canonicalForm d (UniversalCover x₀)))
    (isBasic_mextDeriv_canonicalForm x₀ hdim hsub.contMDiff hs hfib)
  have hβ : SmoothForm.mpullback p hsub.contMDiff β = _ := SmoothForm.mpullback_descendedForm
  obtain ⟨cs', hm', ⟨D⟩⟩ := exists_euclidean_model
    (ProperSMul.QuotientModelSpace ℝ (Model (2 * d + 1)))
    (AddAction.orbitRel.Quotient ℝ (UnitBundle d (UniversalCover x₀))) hdim
  have hq : ContMDiff (𝓡 (2 * d + 1)) (𝓡 (2 * d)) ∞ (D.symm ∘ p) :=
    D.symm.contMDiff.comp hsub.contMDiff
  exact ⟨{
    carrier := AddAction.orbitRel.Quotient ℝ (UnitBundle d (UniversalCover x₀))
    charted := cs'
    smooth := hm'
    q := D.symm ∘ p
    surjective := D.symm.surjective.comp hsurj
    contMDiff_q := hq
    submersion := fun v => by
      rw [mfderiv_comp v (D.symm.contMDiff.mdifferentiable (by simp) _)
        (hsub.contMDiff.mdifferentiable (by simp) v)]
      exact (D.symm.isLocalDiffeomorph.isInvertible_mfderiv (by simp) (p v)).surjective.comp (hs v)
    fibre := fun v w => D.symm.injective.eq_iff.trans (hfib v w)
    form := SmoothForm.mpullback D D.contMDiff β
    pullback_form := by
      rw [← LinearMap.comp_apply, ← SmoothForm.mpullback_comp, ← hβ]
      refine SmoothForm.mpullback_congr _ _ (funext fun v => ?_) _
      exact D.apply_symm_apply (p v) }⟩

end

end ContactRigidity
