-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Main
public import ContactRigidity.Marked.FreeFlow
public import ContactRigidity.Defs.Anosov

/-!
# An equivariant conjugacy of the lifted geodesic flows is smooth

An equivariant homeomorphism between the unit bundles of the universal covers that conjugates the
geodesic flows with the same time descends to the closed unit bundles. There the rigidity theorem
applies, so the conjugacy is a diffeomorphism and preserves the canonical contact forms. The same
follows for the lift.
-/

@[expose] public section

open scoped Manifold ContDiff Topology TauCeti
open TauCeti Bundle Module Set Filter

namespace ContactRigidity

universe u

variable {d : ℕ} {N N' : ClosedManifold.{u} d} {x₀ : N} {x₀' : N'}
  {Ψ : FundamentalGroup N x₀ ≃* FundamentalGroup N' x₀'}

/-- An equivariant continuous map descends to the closed unit bundles. -/
theorem exists_descend {H : UnitBundle d (UniversalCover x₀) → UnitBundle d (UniversalCover x₀')}
    (hH : Continuous H) (he : ∀ γ v, H (unitDeck γ v) = unitDeck (Ψ γ) (H v)) :
    ∃ h : UnitBundle d N → UnitBundle d N', Continuous h ∧
      ∀ v, h (unitProj N x₀ v) = unitProj N' x₀' (H v) := by
  have hs := surjective_unitProj N x₀
  have hl := isLocalDiffeomorph_unitProj N x₀
  have h1 : ∀ v, unitProj N' x₀' (H (Function.surjInv hs (unitProj N x₀ v))) =
      unitProj N' x₀' (H v) := fun v => by
    obtain ⟨γ, hγ⟩ := unitProj_eq_iff.1 (Function.surjInv_eq hs (unitProj N x₀ v))
    refine (unitProj_unitDeck (Ψ γ) _).symm.trans ?_
    rw [← he, hγ]
  refine ⟨fun w => unitProj N' x₀' (H (Function.surjInv hs w)), ?_, h1⟩
  refine (hl.isLocalHomeomorph.isOpenMap.isQuotientMap hl.contMDiff.continuous hs).continuous_iff.2
      ?_
  exact ((isLocalDiffeomorph_unitProj N' x₀').contMDiff.continuous.comp hH).congr
    fun v => (h1 v).symm

/-- An equivariant homeomorphism descends to a homeomorphism of the closed unit bundles. -/
theorem exists_descend_homeomorph
    (H : UnitBundle d (UniversalCover x₀) ≃ₜ UnitBundle d (UniversalCover x₀'))
    (he : ∀ γ v, H (unitDeck γ v) = unitDeck (Ψ γ) (H v)) :
    ∃ h : UnitBundle d N ≃ₜ UnitBundle d N',
      ∀ v, h (unitProj N x₀ v) = unitProj N' x₀' (H v) := by
  have he' : ∀ γ v, H.symm (unitDeck γ v) = unitDeck (Ψ.symm γ) (H.symm v) := fun γ v => by
    rw [Homeomorph.symm_apply_eq, he, MulEquiv.apply_symm_apply, Homeomorph.apply_symm_apply]
  obtain ⟨h, hc, h1⟩ := exists_descend H.continuous he
  obtain ⟨k, kc, k1⟩ := exists_descend (Ψ := Ψ.symm) H.symm.continuous he'
  refine ⟨⟨⟨h, k, fun w => ?_, fun w => ?_⟩, hc, kc⟩, h1⟩
  · obtain ⟨v, rfl⟩ := surjective_unitProj N x₀ w
    rw [h1, k1, Homeomorph.symm_apply_apply]
  · obtain ⟨v, rfl⟩ := surjective_unitProj N' x₀' w
    rw [k1, h1, Homeomorph.apply_symm_apply]

/-- A continuous lift of a smooth map through a local diffeomorphism is smooth. -/
theorem contMDiff_of_lift {H : UnitBundle d (UniversalCover x₀) → UnitBundle d (UniversalCover x₀')}
    (hH : Continuous H) {h : UnitBundle d N → UnitBundle d N'}
    (hh : ContMDiff (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) ∞ h)
    (h1 : ∀ v, h (unitProj N x₀ v) = unitProj N' x₀' (H v)) :
    ContMDiff (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) ∞ H := by
  intro v
  have hp := isLocalDiffeomorph_unitProj N' x₀' (H v)
  have h2 : ContMDiffAt (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) ∞
      (hp.localInverse ∘ fun w => h (unitProj N x₀ w)) v := by
    refine ContMDiffAt.comp_of_eq (y := unitProj N' x₀' (H v)) ?_
      (hh.comp (isLocalDiffeomorph_unitProj N x₀).contMDiff v) (h1 v)
    exact hp.contMDiffAt_localInverse
  refine h2.congr_of_eventuallyEq ?_
  have h3 := hH.continuousAt.eventually hp.localInverse_eventuallyEq_left
  filter_upwards [h3] with w hw
  have h4 : hp.localInverse (unitProj N' x₀' (H w)) = H w := hw
  rw [Function.comp_apply, h1, h4]

/-- The rigidity theorem for geodesic flows: an equivariant conjugacy with the same time is a
diffeomorphism that preserves the canonical forms, on the closed unit bundles and on the covers. -/
theorem exists_smooth_conjugacy (hSM : StableManifoldTheorem.{u}) (hCL : ClosingLemma.{u})
    (hBLW : SymplecticFiniteJetTheorem) (hJ : JourneTheorem) (hAG : AnosovGeodesicFlow.{u})
    (hd : 1 ≤ d) (hN : N.NegativelyCurved) (hN' : N'.NegativelyCurved)
    (H₀ : UnitBundle d (UniversalCover x₀) ≃ₜ UnitBundle d (UniversalCover x₀'))
    (he : ∀ γ v, H₀ (unitDeck γ v) = unitDeck (Ψ γ) (H₀ v))
    (hf : ∀ t v, H₀ (geodesicFlow d _ t v) = geodesicFlow d _ t (H₀ v)) :
    ∃ (h : UnitBundle d N ≃ₘ^∞⟮𝓡 (2 * d + 1), 𝓡 (2 * d + 1)⟯ UnitBundle d N')
      (H : UnitBundle d (UniversalCover x₀) ≃ₘ^∞⟮𝓡 (2 * d + 1), 𝓡 (2 * d + 1)⟯
        UnitBundle d (UniversalCover x₀')),
      (∀ v, H v = H₀ v) ∧
      (∀ t v, h (geodesicFlow d N t v) = geodesicFlow d N' t (h v)) ∧
      SmoothForm.mpullback h h.contMDiff (canonicalForm d N') = canonicalForm d N ∧
      (∀ v, unitProj N' x₀' (H v) = h (unitProj N x₀ v)) ∧
      SmoothForm.mpullback H H.contMDiff (canonicalForm d (UniversalCover x₀')) =
        canonicalForm d (UniversalCover x₀) := by
  obtain ⟨h, h1⟩ := exists_descend_homeomorph H₀ he
  have h2 : ∀ t v, h (geodesicFlow d N t v) = geodesicFlow d N' t (h v) := fun t v => by
    obtain ⟨w, rfl⟩ := surjective_unitProj N x₀ v
    rw [← unitProj_flow, h1, hf, unitProj_flow, h1]
  obtain ⟨h3, h4, h5⟩ := smooth_rigidity hSM hCL hBLW hJ hd (canonicalForm d N)
    (isContactForm_canonicalForm d N) (canonicalForm d N') (isContactForm_canonicalForm d N')
    (hAG d N hd hN) (hAG d N' hd hN') h (fun t v => by rw [reebFlow_eq, reebFlow_eq, h2])
  have h6 : ∀ v, h.symm (unitProj N' x₀' v) = unitProj N x₀ (H₀.symm v) := fun v => by
    rw [Homeomorph.symm_apply_eq, h1, Homeomorph.apply_symm_apply]
  let hs : UnitBundle d N ≃ₘ^∞⟮𝓡 (2 * d + 1), 𝓡 (2 * d + 1)⟯ UnitBundle d N' :=
    ⟨h.toEquiv, h3, h4⟩
  let Hs : UnitBundle d (UniversalCover x₀) ≃ₘ^∞⟮𝓡 (2 * d + 1), 𝓡 (2 * d + 1)⟯
      UnitBundle d (UniversalCover x₀') :=
    ⟨H₀.toEquiv, contMDiff_of_lift H₀.continuous h3 h1, contMDiff_of_lift H₀.symm.continuous h4 h6⟩
  have h7 : SmoothForm.mpullback hs hs.contMDiff (canonicalForm d N') = canonicalForm d N := by
    apply Subtype.ext
    funext v
    ext w
    have h8 : w = ![w 0] := by
      funext i
      fin_cases i
      rfl
    rw [SmoothForm.coe_mpullback, mpullback_apply]
    have h9 := h5 v (w 0)
    rw [← h8] at h9
    refine Eq.trans ?_ h9
    congr 1
    funext i
    fin_cases i
    rfl
  refine ⟨hs, Hs, fun v => rfl, h2, h7, fun v => (h1 v).symm, ?_⟩
  have h10 := mpullback_unitMap (UniversalCover.isLocalRiemannianIsometry_proj (I := 𝓡 (d + 1)) x₀)
  have h11 := mpullback_unitMap (UniversalCover.isLocalRiemannianIsometry_proj (I := 𝓡 (d + 1)) x₀')
  have h12 := SmoothForm.mpullback_comp (F := ℝ) (k := 1) Hs (unitProj N' x₀') Hs.contMDiff
    (isLocalDiffeomorph_unitProj N' x₀').contMDiff
  have h13 := SmoothForm.mpullback_comp (F := ℝ) (k := 1) (unitProj N x₀) hs
    (isLocalDiffeomorph_unitProj N x₀).contMDiff hs.contMDiff
  have h14 : unitProj N' x₀' ∘ Hs = hs ∘ unitProj N x₀ := funext fun v => (h1 v).symm
  rw [← h10, ← h11, ← h7]
  change SmoothForm.mpullback Hs _ (SmoothForm.mpullback (unitProj N' x₀') _ _) =
    SmoothForm.mpullback (unitProj N x₀) _ (SmoothForm.mpullback hs _ _)
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← h12, ← h13]
  simp only [h14]

end ContactRigidity
