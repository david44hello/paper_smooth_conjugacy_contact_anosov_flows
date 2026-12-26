-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Marked.Conjugacy
public import ContactRigidity.Marked.Smooth
public import ContactRigidity.Marked.Induced
public import ContactRigidity.Marked.Quotient
public import ContactRigidity.Marked.Volume

/-!
# Marked lengths, Liouville currents and volume
-/

@[expose] public section

open scoped Manifold ContDiff Topology TauCeti
open TauCeti Bundle Set MeasureTheory

namespace ContactRigidity

universe u

/-- **Corollary 6.1.** Let `N` and `N'` be closed connected Riemannian manifolds of dimension
`d + 1 ≥ 2` with negative sectional curvature, and let `Ψ` be an isomorphism of their fundamental
groups. Suppose that closed geodesics in corresponding free homotopy classes have the same length,
for every nontrivial class, iterates counted. Then the geodesic flows with unit speed have a smooth
conjugacy with the same time that preserves the canonical contact forms and respects the marking.
The map on oriented geodesics of the universal covers that `Ψ` gives on pairs of end points is a
smooth diffeomorphism. It preserves the reduced symplectic forms and carries the Liouville current
to the Liouville current. The two manifolds have the same volume.

Eight published theorems are hypotheses. The first four are those of Theorem 1.1: the stable
manifold theorem for Anosov flows (`hSM`), the Anosov closing lemma (`hCL`), the theorem of
Banyaga, de la Llave and Wayne on finite jets (`hBLW`) and Journé's regularity lemma (`hJ`). The
others are the Anosov property of geodesic flows in negative curvature (`hAG`), the marked orbit
equivalence (`hMOE`), the transitivity of Anosov flows with dense periodic points on connected
manifolds (`hT`) and Livšic's theorem (`hL`). -/
theorem marked_length_rigidity (hSM : StableManifoldTheorem.{u}) (hCL : ClosingLemma.{u})
    (hBLW : SymplecticFiniteJetTheorem) (hJ : JourneTheorem) (hAG : AnosovGeodesicFlow.{u})
    (hMOE : MarkedOrbitEquivalence.{u}) (hT : AnosovTransitivity.{u}) (hL : LivsicTheorem.{u})
    {d : ℕ} (hd : 1 ≤ d) (N N' : ClosedManifold.{u} d) (hN : N.NegativelyCurved)
    (hN' : N'.NegativelyCurved) (x₀ : N) (x₀' : N')
    (Ψ : FundamentalGroup N x₀ ≃* FundamentalGroup N' x₀')
    (hlen : EqualMarkedLengths N N' x₀ x₀' Ψ) : MarkedRigidity N N' x₀ x₀' Ψ := by
  obtain ⟨H₀, he, hf⟩ := exists_lift_conjugacy hd hCL hAG hMOE hT hL hN hN' Ψ hlen
  obtain ⟨h, H, h1, h2, h3, h4, h5⟩ :=
    exists_smooth_conjugacy hSM hCL hBLW hJ hAG hd hN hN' H₀ he hf
  have he' : ∀ γ v, H (unitDeck γ v) = unitDeck (Ψ γ) (H v) := fun γ v => by rw [h1, h1, he]
  have hf' : ∀ t v, H (geodesicFlow d _ t v) = geodesicFlow d _ t (H v) := fun t v => by
    rw [h1, h1, hf]
  refine ⟨⟨h, H, h2, h3, h4, he', fun G G' => ?_⟩,
    ⟨nonempty_geodesicSpace hd hN x₀, nonempty_geodesicSpace hd hN' x₀'⟩,
    volume_eq_of_mpullback N N' h h3⟩
  obtain ⟨k, hk⟩ := G.exists_induced_diffeomorph G' H hf'
  have h6 := G.mpullback_form G' H h5 k hk
  refine ⟨k, hk, fun v v' hv => ?_, h6, G.map_current G' k h6⟩
  exact hasImageEndpoints_of_conjugacy hN' H.contMDiff.continuous he' hf'
    ((G'.fibre _ _).1 ((hk v).symm.trans hv))

end ContactRigidity
