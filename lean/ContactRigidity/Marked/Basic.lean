-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Defs.Anosov
public import TauCeti.Geometry.Manifold.Flow.Covering
public import TauCeti.Geometry.Manifold.Flow.Related

/-!
# The geodesic flow of a closed manifold and of its universal cover

Local isometries induce maps of the unit bundles that preserve the canonical contact form, so they
commute with the geodesic flows. This gives the complete geodesic flow of the universal cover, with
the deck transformations acting on it.
-/

@[expose] public section

open scoped Manifold ContDiff Topology TauCeti
open TauCeti Bundle Module Set MeasureTheory

namespace ContactRigidity

noncomputable section

universe u

section UnitMap

variable {d : ℕ} {M M' : Type*} [TopologicalSpace M] [ChartedSpace (Model (d + 1)) M]
  [IsManifold (𝓡 (d + 1)) ∞ M] [RiemannianBundle (fun x : M => TangentSpace (𝓡 (d + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡 (d + 1)) ∞ (Model (d + 1))
    (fun x : M => TangentSpace (𝓡 (d + 1)) x)]
  [TopologicalSpace M'] [ChartedSpace (Model (d + 1)) M']
  [IsManifold (𝓡 (d + 1)) ∞ M'] [RiemannianBundle (fun x : M' => TangentSpace (𝓡 (d + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡 (d + 1)) ∞ (Model (d + 1))
    (fun x : M' => TangentSpace (𝓡 (d + 1)) x)]
  {f : M → M'} (hf : IsLocalRiemannianIsometry (𝓡 (d + 1)) (𝓡 (d + 1)) f)

theorem val_unitMap (v : UnitBundle d M) : (unitMap hf v).val =
    IsLocalDiffeomorph.cotangent (hf.isLocalDiffeomorph (n := ∞) (by simp) le_rfl) v.val := rfl

theorem foot_unitMap (v : UnitBundle d M) : (unitMap hf v).foot = f v.foot := by
  rw [UnitBundle.foot, val_unitMap, IsLocalDiffeomorph.proj_cotangent]
  rfl

/-- A map into the unit bundle is smooth if it is smooth as a map into the cotangent bundle. -/
theorem contMDiff_unitBundle_iff {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    {g : X → UnitBundle d M} : ContMDiff J (𝓡 (2 * d + 1)) ∞ g ↔
      ContMDiff J ((𝓡 (d + 1)).prod 𝓘(ℝ, Model (d + 1) →L[ℝ] ℝ)) ∞ (fun x => (g x).val) := by
  refine ⟨fun h => (UnitBundle.contMDiff_val d M).comp h, fun h => ?_⟩
  have h1 : ContMDiff J 𝓘(ℝ, Fin (finrank ℝ (Model (d + 1) × (Model (d + 1) →L[ℝ] ℝ)) - 1) → ℝ) ∞
      (fun x => unitDiffeomorph d M (g x)) := by
    refine (ContMDiff.iff_comp_isImmersion
      CotangentBundle.isSmoothEmbedding_coe_cosphereBundle.isImmersion).2 ⟨?_, ?_⟩
    · refine continuous_induced_rng.2 ?_
      exact h.continuous.congr fun x => (coe_unitDiffeomorph d M (g x)).symm
    · exact h.congr fun x => coe_unitDiffeomorph d M (g x)
  have h2 := (unitDiffeomorph d M).symm.contMDiff.comp h1
  exact h2.congr fun x => ((unitDiffeomorph d M).symm_apply_apply (g x)).symm

theorem injective_mfderiv_val (v : UnitBundle d M) : Function.Injective
    (mfderiv (𝓡 (2 * d + 1)) ((𝓡 (d + 1)).prod 𝓘(ℝ, Model (d + 1) →L[ℝ] ℝ)) UnitBundle.val v) := by
  have h1 : (UnitBundle.val : UnitBundle d M → _) =
      (Subtype.val : CotangentBundle.cosphereBundle (𝓡 (d + 1)) M → _) ∘ unitDiffeomorph d M :=
    (funext (coe_unitDiffeomorph d M)).symm
  have h2 := CotangentBundle.isSmoothEmbedding_coe_cosphereBundle (I := 𝓡 (d + 1)) (M := M)
  rw [h1, mfderiv_comp v (h2.contMDiff.mdifferentiable (by simp) _)
    ((unitDiffeomorph d M).contMDiff.mdifferentiable (by simp) _)]
  exact (h2.isImmersion.mfderiv_injective (by simp) _).comp
    ((unitDiffeomorph d M).isLocalDiffeomorph.isInvertible_mfderiv (by simp) v).injective

theorem isLocalDiffeomorph_unitMap :
    IsLocalDiffeomorph (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) ∞ (unitMap hf) := by
  have hl := hf.isLocalDiffeomorph (n := ∞) (by simp) le_rfl
  have h1 : ContMDiff (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) ∞ (unitMap hf) :=
    contMDiff_unitBundle_iff.2 (hl.contMDiff_cotangent.comp (UnitBundle.contMDiff_val d M))
  refine isLocalDiffeomorph_of_mfderiv_eq h1 (by simp) fun v => ?_
  have h2 := mfderiv_comp v ((UnitBundle.contMDiff_val d M').mdifferentiable (by simp) _)
    (h1.mdifferentiable (by simp) v)
  have h3 := mfderiv_comp v (hl.contMDiff_cotangent.mdifferentiable (by simp) _)
    ((UnitBundle.contMDiff_val d M).mdifferentiable (by simp) v)
  have h4 : Function.Injective (mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) (unitMap hf) v) := by
    have h5 := (hl.isLocalDiffeomorph_cotangent.isInvertible_mfderiv (by simp) v.val).injective.comp
      (injective_mfderiv_val v)
    refine Function.Injective.of_comp (f := mfderiv (𝓡 (2 * d + 1))
      ((𝓡 (d + 1)).prod 𝓘(ℝ, Model (d + 1) →L[ℝ] ℝ)) UnitBundle.val (unitMap hf v)) ?_
    intro a b hab
    apply h5
    have h6 := h2.symm.trans h3
    exact ((DFunLike.congr_fun h6 a).symm.trans hab).trans (DFunLike.congr_fun h6 b)
  let L : Model (2 * d + 1) →L[ℝ] Model (2 * d + 1) :=
    mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) (unitMap hf) v
  exact ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap h4).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ => rfl⟩

theorem contMDiff_unitMap : ContMDiff (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) ∞ (unitMap hf) :=
  (isLocalDiffeomorph_unitMap hf).contMDiff

theorem mpullback_unitMap : SmoothForm.mpullback (unitMap hf) (contMDiff_unitMap hf)
    (canonicalForm d M') = canonicalForm d M := by
  have hl := hf.isLocalDiffeomorph (n := ∞) (by simp) le_rfl
  have h1 := SmoothForm.mpullback_comp (F := ℝ) (k := 1) (unitMap hf) (UnitBundle.val (M := M'))
    (contMDiff_unitMap hf) (UnitBundle.contMDiff_val d M')
  have h2 := SmoothForm.mpullback_comp (F := ℝ) (k := 1)
      (UnitBundle.val (d := d) (M := M)) hl.cotangent
    (UnitBundle.contMDiff_val d M) hl.contMDiff_cotangent
  rw [canonicalForm, canonicalForm, ← LinearMap.comp_apply, ← h1,
    ← hl.mpullback_cotangent_liouvilleForm, ← LinearMap.comp_apply, ← h2]
  rfl

theorem mfderiv_unitMap_reeb (v : UnitBundle d M) :
    mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) (unitMap hf) v ((canonicalForm d M).reebVectorField v) =
      (canonicalForm d M').reebVectorField (unitMap hf v) := by
  have h1 := (isContactForm_canonicalForm d M').mfderiv_reebVectorField_mpullback (unitMap hf)
    (contMDiff_unitMap hf)
    (fun v => ((isLocalDiffeomorph_unitMap hf).isInvertible_mfderiv (by simp) v).bijective) v
  rwa [mpullback_unitMap hf] at h1

theorem unitMap_congr {f' : M → M'} (hf' : IsLocalRiemannianIsometry (𝓡 (d + 1)) (𝓡 (d + 1)) f')
    (h : f = f') (v : UnitBundle d M) : unitMap hf v = unitMap hf' v := by
  subst h
  rfl

theorem unitMap_id (h : IsLocalRiemannianIsometry (𝓡 (d + 1)) (𝓡 (d + 1)) (id : M → M))
    (v : UnitBundle d M) : unitMap h v = v :=
  Subtype.ext (congrFun (IsLocalDiffeomorph.cotangent_id
    (h.isLocalDiffeomorph (n := ∞) (by simp) le_rfl)) v.val)

theorem unitMap_comp {M'' : Type*} [TopologicalSpace M''] [ChartedSpace (Model (d + 1)) M'']
    [IsManifold (𝓡 (d + 1)) ∞ M''] [RiemannianBundle (fun x : M'' => TangentSpace (𝓡 (d + 1)) x)]
    [IsContMDiffRiemannianBundle (𝓡 (d + 1)) ∞ (Model (d + 1))
      (fun x : M'' => TangentSpace (𝓡 (d + 1)) x)] {g : M' → M''}
    (hg : IsLocalRiemannianIsometry (𝓡 (d + 1)) (𝓡 (d + 1)) g)
    (hgf : IsLocalRiemannianIsometry (𝓡 (d + 1)) (𝓡 (d + 1)) (g ∘ f)) (v : UnitBundle d M) :
    unitMap hgf v = unitMap hg (unitMap hf v) :=
  Subtype.ext (congrFun (IsLocalDiffeomorph.cotangent_comp
    (hg.isLocalDiffeomorph (n := ∞) (by simp) le_rfl)
    (hf.isLocalDiffeomorph (n := ∞) (by simp) le_rfl)
    (hgf.isLocalDiffeomorph (n := ∞) (by simp) le_rfl)) v.val)

/-- The unit map of a local isometry is injective on each fibre. -/
theorem unitMap_injective_of_foot {v w : UnitBundle d M} (h : v.foot = w.foot)
    (hvw : unitMap hf v = unitMap hf w) : v = w := by
  have hl := hf.isLocalDiffeomorph (n := ∞) (by simp) le_rfl
  have h1 : hl.cotangent v.val = hl.cotangent w.val := congrArg UnitBundle.val hvw
  obtain ⟨⟨x, p⟩, hp⟩ := v
  obtain ⟨⟨y, q⟩, hq⟩ := w
  obtain rfl : x = y := h
  refine Subtype.ext (congrArg (TotalSpace.mk' (Model (d + 1) →L[ℝ] ℝ) x) ?_)
  ext u
  rw [IsLocalDiffeomorph.cotangent_apply, IsLocalDiffeomorph.cotangent_apply] at h1
  have h2 := eq_of_heq (TotalSpace.mk.inj h1).2
  have h3 := (hl x).mfderivToContinuousLinearEquiv_symm_mfderiv_apply (by simp) u
  have h4 := DFunLike.congr_fun h2 (mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) f x u)
  exact ((congrArg p h3).symm.trans h4).trans (congrArg q h3)

theorem surjective_unitMap (hs : Function.Surjective f) :
    Function.Surjective (unitMap (d := d) hf) := by
  intro w
  have hl := hf.isLocalDiffeomorph (n := ∞) (by simp) le_rfl
  obtain ⟨z, hz⟩ := hl.cotangent_surjective_iff.2 hs w.val
  refine ⟨⟨z, ?_⟩, Subtype.ext hz⟩
  have h1 := norm_snd_cotangent hf z
  rw [hz] at h1
  exact h1.symm.trans w.2

end UnitMap

section Cover

variable {d : ℕ} (N : ClosedManifold.{u} d) (x₀ : N)

theorem reebFlow_eq (t : ℝ) (v : UnitBundle d N) :
    reebFlow (canonicalForm d N) (isContactForm_canonicalForm d N) t v = geodesicFlow d N t v := by
  rw [reebFlow, geodesicFlow, flowOf_apply, globalFlow_apply]

theorem surjective_unitProj : Function.Surjective (unitProj N x₀) :=
  haveI : PathConnectedSpace N := (𝓡 (d + 1)).pathConnectedSpace N
  surjective_unitMap _ UniversalCover.proj_surjective

theorem isLocalDiffeomorph_unitProj :
    IsLocalDiffeomorph (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) ∞ (unitProj N x₀) :=
  isLocalDiffeomorph_unitMap _

variable {N x₀}

theorem unitDeck_one (v : UnitBundle d (UniversalCover x₀)) :
    unitDeck (1 : FundamentalGroup N x₀) v = v := by
  have h1 : (fun z : UniversalCover x₀ => (1 : FundamentalGroup N x₀) • z) = id :=
    funext fun z => one_smul _ z
  have h2 : IsLocalRiemannianIsometry (𝓡 (d + 1)) (𝓡 (d + 1))
    (id : UniversalCover x₀ → UniversalCover x₀) := IsLocalRiemannianIsometry.id _ _
  exact (unitMap_congr _ h2 h1 v).trans (unitMap_id h2 v)

theorem unitDeck_mul (γ γ' : FundamentalGroup N x₀) (v : UnitBundle d (UniversalCover x₀)) :
    unitDeck (γ * γ') v = unitDeck γ (unitDeck γ' v) := by
  have h1 : (fun z : UniversalCover x₀ => (γ * γ') • z) =
      (fun z : UniversalCover x₀ => γ • z) ∘ fun z => γ' • z := funext fun z => mul_smul γ γ' z
  have h2 : IsLocalRiemannianIsometry (𝓡 (d + 1)) (𝓡 (d + 1))
      ((fun z : UniversalCover x₀ => γ • z) ∘ fun z => γ' • z) := by
    rw [← h1]
    exact isLocalRiemannianIsometry_smul _
  exact (unitMap_congr _ h2 h1 v).trans (unitMap_comp _ _ h2 v)

theorem foot_unitDeck (γ : FundamentalGroup N x₀) (v : UnitBundle d (UniversalCover x₀)) :
    (unitDeck γ v).foot = γ • v.foot := foot_unitMap _ v

theorem foot_unitProj (v : UnitBundle d (UniversalCover x₀)) :
    (unitProj N x₀ v).foot = UniversalCover.proj v.foot := foot_unitMap _ v

theorem continuous_unitDeck (γ : FundamentalGroup N x₀) :
    Continuous (unitDeck (d := d) γ) := (contMDiff_unitMap _).continuous

theorem unitDeck_free {γ : FundamentalGroup N x₀} {v : UnitBundle d (UniversalCover x₀)}
    (h : unitDeck γ v = v) : γ = 1 := by
  have h1 := foot_unitDeck γ v
  rw [h] at h1
  exact IsCancelSMul.right_cancel γ 1 v.foot (h1.symm.trans (one_smul _ _).symm)

theorem unitProj_unitDeck (γ : FundamentalGroup N x₀) (v : UnitBundle d (UniversalCover x₀)) :
    unitProj N x₀ (unitDeck γ v) = unitProj N x₀ v := by
  have h1 : (UniversalCover.proj : UniversalCover x₀ → N) ∘ (fun z : UniversalCover x₀ => γ • z) =
      UniversalCover.proj := funext (UniversalCover.proj_smul γ)
  have h2 : IsLocalRiemannianIsometry (𝓡 (d + 1)) (𝓡 (d + 1))
      ((UniversalCover.proj : UniversalCover x₀ → N) ∘ fun z : UniversalCover x₀ => γ • z) := by
    rw [h1]
    exact UniversalCover.isLocalRiemannianIsometry_proj x₀
  exact (unitMap_comp _ _ h2 v).symm.trans (unitMap_congr h2 _ h1 v)

theorem unitProj_eq_iff {v w : UnitBundle d (UniversalCover x₀)} :
    unitProj N x₀ v = unitProj N x₀ w ↔ ∃ γ : FundamentalGroup N x₀, unitDeck γ v = w := by
  constructor
  · intro h
    have h1 : UniversalCover.proj v.foot = UniversalCover.proj w.foot := by
      rw [← foot_unitProj, ← foot_unitProj, h]
    obtain ⟨γ, hγ⟩ := UniversalCover.proj_eq_iff_mem_orbit.1 h1.symm
    refine ⟨γ, unitMap_injective_of_foot (UniversalCover.isLocalRiemannianIsometry_proj x₀)
      ((foot_unitDeck γ v).trans hγ) ?_⟩
    exact (unitProj_unitDeck γ v).trans h
  · rintro ⟨γ, rfl⟩
    exact (unitProj_unitDeck γ v).symm

variable (N x₀)

/-- The action of the fundamental group on the unit bundle of the universal cover. -/
@[instance_reducible]
def unitDeckAction : MulAction (FundamentalGroup N x₀) (UnitBundle d (UniversalCover x₀)) where
  smul := unitDeck
  one_smul := unitDeck_one
  mul_smul := unitDeck_mul

theorem isCoveringMap_unitProj : IsCoveringMap (unitProj N x₀) := by
  let := unitDeckAction N x₀
  have hp : IsQuotientCoveringMap (unitProj N x₀) (FundamentalGroup N x₀) :=
    { toIsQuotientMap :=
        ((isLocalDiffeomorph_unitProj N x₀).isLocalHomeomorph.isOpenMap.isQuotientMap
        (isLocalDiffeomorph_unitProj N x₀).contMDiff.continuous (surjective_unitProj N x₀))
      continuous_const_smul := fun γ => continuous_unitDeck γ
      apply_eq_iff_mem_orbit := fun {v w} => by
        rw [eq_comm, unitProj_eq_iff]
        rfl
      disjoint := fun v => by
        obtain ⟨U, hU, h1⟩ := UniversalCover.exists_nhds_smul_disjoint v.foot
        have h2 : Continuous (UnitBundle.foot : UnitBundle d (UniversalCover x₀) → _) :=
          (FiberBundle.continuous_proj _ _).comp continuous_subtypeVal
        refine ⟨UnitBundle.foot ⁻¹' U, h2.continuousAt.preimage_mem_nhds hU, fun γ hγ => h1 γ ?_⟩
        obtain ⟨_, ⟨w, hw, rfl⟩, hw'⟩ := hγ
        exact ⟨γ • w.foot, ⟨w.foot, hw, rfl⟩, by rw [← foot_unitDeck]; exact hw'⟩ }
  exact hp.isCoveringMap

/-- The Reeb field of the universal cover is complete. -/
theorem isComplete_cover :
    IsCompleteVectorField (canonicalForm d (UniversalCover x₀)).reebVectorField :=
  (isCoveringMap_unitProj N x₀).isCompleteVectorField_of_isLocalDiffeomorph
    (isLocalDiffeomorph_unitProj N x₀) (by simp)
    (fun v => mfderiv_unitMap_reeb (UniversalCover.isLocalRiemannianIsometry_proj x₀) v)
    (isCompleteVectorField_of_compactSpace (reeb_contMDiff_one (isContactForm_canonicalForm d N)))

theorem contMDiff_reeb_cover : ContMDiff (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)).tangent ∞
    (fun v => (⟨v, (canonicalForm d (UniversalCover x₀)).reebVectorField v⟩ :
      TangentBundle (𝓡 (2 * d + 1)) (UnitBundle d (UniversalCover x₀)))) :=
  (isContactForm_canonicalForm d (UniversalCover x₀)).contMDiff_reebVectorField

/-- The geodesic flow of the universal cover as a flow. -/
def coverFlow : Flow ℝ (UnitBundle d (UniversalCover x₀)) :=
  globalFlow (canonicalForm d (UniversalCover x₀)).reebVectorField
    ((contMDiff_reeb_cover N x₀).of_le (by simp)) (isComplete_cover N x₀)

theorem coverFlow_apply (t : ℝ) (v : UnitBundle d (UniversalCover x₀)) :
    coverFlow N x₀ t v = geodesicFlow d (UniversalCover x₀) t v := by
  rw [coverFlow, geodesicFlow, flowOf_apply, globalFlow_apply]

theorem isSmoothFlow_coverFlow :
    IsSmoothFlow (canonicalForm d (UniversalCover x₀)).reebVectorField (coverFlow N x₀) where
  smooth := contMDiff_globalFlow_uncurry (n := ⊤) (isComplete_cover N x₀) le_top
    (contMDiff_reeb_cover N x₀)
  integral := isMIntegralCurve_globalFlow ((contMDiff_reeb_cover N x₀).of_le (by simp))
    (isComplete_cover N x₀)

variable {N x₀}

theorem unitProj_flow (t : ℝ) (v : UnitBundle d (UniversalCover x₀)) :
    unitProj N x₀ (geodesicFlow d _ t v) = geodesicFlow d N t (unitProj N x₀ v) :=
  ((contMDiff_unitMap _).mdifferentiable (by simp)).apply_flowOf
    (reeb_contMDiff_one (isContactForm_canonicalForm d N)) (mfderiv_unitMap_reeb _)
    (by rw [(isComplete_cover N x₀).flowDomain_eq_univ]; exact mem_univ _)

theorem unitDeck_flow (γ : FundamentalGroup N x₀) (t : ℝ) (v : UnitBundle d (UniversalCover x₀)) :
    unitDeck γ (geodesicFlow d _ t v) = geodesicFlow d _ t (unitDeck γ v) :=
  ((contMDiff_unitMap _).mdifferentiable (by simp)).apply_flowOf
    ((contMDiff_reeb_cover N x₀).of_le (by simp)) (mfderiv_unitMap_reeb _)
    (by rw [(isComplete_cover N x₀).flowDomain_eq_univ]; exact mem_univ _)

theorem isConnected_dual_sphere {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (h : 1 < finrank ℝ V) :
    IsConnected {p : V →L[ℝ] ℝ | ‖p‖ = 1} := by
  have h1 : {p : V →L[ℝ] ℝ | ‖p‖ = 1} = Metric.sphere 0 1 := by
    ext p
    simp
  rw [h1]
  refine isConnected_sphere ?_ _ zero_le_one
  rw [← Module.finrank_eq_rank, ContinuousLinearMap.dual_finrank_eq]
  exact_mod_cast h

theorem connectedSpace_unitBundle (hd : 1 ≤ d) (N : ClosedManifold.{u} d) :
    ConnectedSpace (UnitBundle d N) := by
  have hc : Continuous (UnitBundle.foot : UnitBundle d N → N) :=
    (FiberBundle.continuous_proj _ _).comp continuous_subtypeVal
  have hrank : ∀ x : N, 1 < finrank ℝ (TangentSpace (𝓡 (d + 1)) x) := fun x => by
    have h1 : finrank ℝ (TangentSpace (𝓡 (d + 1)) x) = d + 1 := finrank_euclideanSpace_fin
    omega
  have hfib : ∀ x : N, IsConnected (UnitBundle.foot ⁻¹' {x} : Set (UnitBundle d N)) := by
    intro x
    have h1 : IsConnected {p : TangentSpace (𝓡 (d + 1)) x →L[ℝ] ℝ | ‖p‖ = 1} :=
      isConnected_dual_sphere (hrank x)
    have : ConnectedSpace {p : TangentSpace (𝓡 (d + 1)) x →L[ℝ] ℝ | ‖p‖ = 1} :=
      isConnected_iff_connectedSpace.1 h1
    let ι : {p : TangentSpace (𝓡 (d + 1)) x →L[ℝ] ℝ | ‖p‖ = 1} → UnitBundle d N :=
      fun p => ⟨TotalSpace.mk' (Model (d + 1) →L[ℝ] ℝ) x p.1, p.2⟩
    have hι : Continuous ι := by
      refine continuous_induced_rng.2 ?_
      exact (FiberBundle.continuous_totalSpaceMk (Model (d + 1) →L[ℝ] ℝ)
        (fun y : N => TangentSpace (𝓡 (d + 1)) y →L[ℝ] ℝ) x).comp continuous_subtypeVal
    have h2 : range ι = UnitBundle.foot ⁻¹' {x} := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨q, rfl⟩
        exact (rfl : (ι q).foot = x)
      · rintro ⟨⟨y, p⟩, hp⟩ h
        obtain rfl : y = x := h
        exact ⟨⟨p, hp⟩, rfl⟩
    rw [← h2]
    exact isConnected_range hι
  have hs : Function.Surjective (UnitBundle.foot : UnitBundle d N → N) :=
    fun x => (hfib x).nonempty
  have hq : Topology.IsQuotientMap (UnitBundle.foot : UnitBundle d N → N) :=
    hc.isClosedMap.isQuotientMap hc hs
  obtain ⟨x⟩ := (inferInstance : Nonempty N)
  obtain ⟨v, -⟩ := hs x
  have h3 := hq.isCoinducing.preimage_connectedComponent hfib v
  rw [PreconnectedSpace.connectedComponent_eq_univ, preimage_univ] at h3
  exact connectedSpace_iff_connectedComponent.2 ⟨v, h3.symm⟩

end Cover

end

end ContactRigidity
