-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Marked.Cocycle
public import ContactRigidity.Marked.HolderTime
public import ContactRigidity.Marked.Length
public import ContactRigidity.Defs.Anosov
public import ContactRigidity.Global.Density
public import TauCeti.Geometry.Manifold.ChartedSpace

/-!
# The conjugacy with the same time

Two closed negatively curved manifolds with equal marked lengths have an equivariant orbit
equivalence of the geodesic flows of the universal covers. Its change of time is a cocycle that is
invariant under the deck transformations and vanishes on closed orbits. By Livšic's theorem it is a
coboundary, so a change along the orbits gives an equivariant conjugacy with the same time.
-/

@[expose] public section

open scoped Manifold ContDiff Topology TauCeti
open TauCeti Bundle Set MeasureTheory

namespace ContactRigidity

universe u

/-- The periodic points of a contact Anosov flow on a closed manifold are dense. -/
theorem dense_periodic {d : ℕ} {M : Type u} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [ChartedSpace (Model (2 * d + 1)) M] [IsManifold (𝓡 (2 * d + 1)) ∞ M] (hCL : ClosingLemma.{u})
    (A : ContactFlow d M) : Dense {x | ∃ T, 0 < T ∧ A.flow T x = x} := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (Model (2 * d + 1)) M
  have := TopologicalSpace.metrizableSpace_of_t3_secondCountable M
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  have key : ∀ (x : M) (ε : ℝ), 0 < ε → ∃ (y : M) (T : ℝ), 0 < T ∧ A.flow T y = y ∧ dist x y < ε :=
    fun x ε hε => A.exists_periodic hCL x hε
  refine Metric.dense_iff.2 fun x ε hε => ?_
  obtain ⟨y, T, h1, h2, h3⟩ := key x ε hε
  exact ⟨y, by rwa [Metric.mem_ball, dist_comm], T, h1, h2⟩

variable {d : ℕ}

/-- Livšic's theorem for the geodesic flow of a closed negatively curved manifold. -/
theorem exists_livsic_primitive (hd : 1 ≤ d) (hCL : ClosingLemma.{u}) (hAG : AnosovGeodesicFlow.{u})
    (hT : AnosovTransitivity.{u}) (hL : LivsicTheorem.{u}) {N : ClosedManifold.{u} d}
    (hN : N.NegativelyCurved) {f : UnitBundle d N → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : ∀ x, IsHolderWith (n := 2 * d + 1) r f x)
    (hper : ∀ x T, 0 < T → geodesicFlow d N T x = x →
      ∫ t in (0 : ℝ)..T, f (geodesicFlow d N t x) = 0) :
    ∃ u : UnitBundle d N → ℝ, Continuous u ∧
      ∀ x t, ∫ s in (0 : ℝ)..t, f (geodesicFlow d N s x) = u (geodesicFlow d N t x) - u x := by
  have := connectedSpace_unitBundle hd N
  have hα := isContactForm_canonicalForm d N
  have hA := hAG d N hd hN
  have hφ := isSmoothFlow_reebFlow hα
  have h1 := dense_periodic hCL (⟨canonicalForm d N, hα, reebFlow (canonicalForm d N) hα, hφ,
    Classical.choice hA⟩ : ContactFlow d (UnitBundle d N))
  have h2 := hT (2 * d + 1) (UnitBundle d N) _ _ hφ hA h1
  have h3 := hL (2 * d + 1) (UnitBundle d N) _ _ hφ hA h2 f r hr hf
  simp only [reebFlow_eq] at h3
  exact h3 hper

section Descend

variable {N : ClosedManifold.{u} d} {x₀ : N}

/-- A function on the unit bundle of the universal cover that is invariant under the deck
transformations and locally Hölder continuous descends to a function with the same property. -/
theorem exists_descend_isHolderWith {g : UnitBundle d (UniversalCover x₀) → ℝ}
    (hinv : ∀ (γ : FundamentalGroup N x₀) v, g (unitDeck γ v) = g v) {r : ℝ} (hr : 0 < r)
    (hg : ∀ v, IsHolderWith (n := 2 * d + 1) r g v) :
    ∃ f : UnitBundle d N → ℝ, (∀ v, f (unitProj N x₀ v) = g v) ∧
      ∀ x, IsHolderWith (n := 2 * d + 1) r f x := by
  have hs := surjective_unitProj N x₀
  have h1 : ∀ v, g (Function.surjInv hs (unitProj N x₀ v)) = g v := fun v => by
    obtain ⟨γ, hγ⟩ := unitProj_eq_iff.1 (Function.surjInv_eq hs (unitProj N x₀ v))
    exact (hinv γ _).symm.trans (congrArg g hγ)
  refine ⟨fun x => g (Function.surjInv hs x), h1, fun x => ?_⟩
  obtain ⟨v, rfl⟩ := hs x
  have hl := isLocalDiffeomorph_unitProj N x₀ v
  have h2 := (hg (hl.localInverse (unitProj N x₀ v))).comp_contMDiffAt hr
    (hl.contMDiffAt_localInverse.of_le (by simp))
  refine h2.congr ?_
  filter_upwards [hl.localInverse_eventuallyEq_right] with y hy
  exact (congrArg (fun z => g (Function.surjInv hs z)) hy).symm.trans (h1 _)

end Descend

/-- **The conjugacy with the same time.** Two closed negatively curved manifolds with equal marked
lengths have an equivariant homeomorphism between the unit bundles of the universal covers that
conjugates the geodesic flows with the same time. -/
theorem exists_lift_conjugacy {d : ℕ} (hd : 1 ≤ d) (hCL : ClosingLemma.{u})
    (hAG : AnosovGeodesicFlow.{u}) (hMOE : MarkedOrbitEquivalence.{u})
    (hT : AnosovTransitivity.{u}) (hL : LivsicTheorem.{u}) {N N' : ClosedManifold.{u} d}
    (hN : N.NegativelyCurved) (hN' : N'.NegativelyCurved) {x₀ : N} {x₀' : N'}
    (Ψ : FundamentalGroup N x₀ ≃* FundamentalGroup N' x₀')
        (hlen : EqualMarkedLengths N N' x₀ x₀' Ψ) :
    ∃ H : UnitBundle d (UniversalCover x₀) ≃ₜ UnitBundle d (UniversalCover x₀'),
      (∀ γ v, H (unitDeck γ v) = unitDeck (Ψ γ) (H v)) ∧
      ∀ t v, H (geodesicFlow d _ t v) = geodesicFlow d _ t (H v) := by
  obtain ⟨F, hFγ, hFτ, r, hr, hFr⟩ := hMOE d N N' hd hN hN' x₀ x₀' Ψ
  choose τ hτ using hFτ
  -- the time is determined by the points
  have huniq : ∀ (w : UnitBundle d (UniversalCover x₀')) (a b : ℝ),
      geodesicFlow d _ a w = geodesicFlow d _ b w → a = b := by
    intro w a b hab
    have h1 : geodesicFlow d _ (a - b) (geodesicFlow d _ b w) = geodesicFlow d _ b w := by
      rw [← geodesicFlow_add, sub_add_cancel, hab]
    exact sub_eq_zero.1 (geodesicFlow_free hN' x₀' h1)
  have hτadd : ∀ s t v, τ v (s + t) = τ (geodesicFlow d _ t v) s + τ v t := by
    intro s t v
    apply huniq (F v)
    rw [← hτ, geodesicFlow_add, hτ, hτ, ← geodesicFlow_add]
  have hτγ : ∀ (γ : FundamentalGroup N x₀) v t, τ (unitDeck γ v) t = τ v t := by
    intro γ v t
    apply huniq (F (unitDeck γ v))
    rw [← hτ, ← unitDeck_flow, hFγ, hτ, unitDeck_flow, hFγ]
  have hτc : Continuous fun p : ℝ × UnitBundle d (UniversalCover x₀) => τ p.2 p.1 :=
    exists_continuous_time hN' x₀' (F.continuous.comp continuous_snd)
      (F.continuous.comp (continuous_geodesicFlow x₀)) fun p => (hτ p.2 p.1).symm
  -- the cocycle
  let c : ℝ → UnitBundle d (UniversalCover x₀) → ℝ := fun t v => τ v t - t
  have hc : Continuous (Function.uncurry c) := hτc.sub continuous_fst
  have hcadd : ∀ s t v, c (s + t) v = c s (coverFlow N x₀ t v) + c t v := by
    intro s t v
    simp only [c, coverFlow_apply, hτadd]
    ring
  have hcγ : ∀ (γ : FundamentalGroup N x₀) t v, c t (unitDeck γ v) = c t v := fun γ t v => by
    simp only [c, hτγ]
  have hbγ : ∀ (γ : FundamentalGroup N x₀) v, cocycleMean c (unitDeck γ v) = cocycleMean c v :=
    fun γ v => by simp only [cocycleMean, hcγ]
  have : LocallyCompactSpace (UnitBundle d (UniversalCover x₀)) :=
    ChartedSpace.locallyCompactSpace (Model (2 * d + 1)) _
  have : FirstCountableTopology (Model (2 * d + 1)) := UniformSpace.firstCountableTopology _
  have : FirstCountableTopology (UnitBundle d (UniversalCover x₀)) :=
    _root_.ChartedSpace.firstCountableTopology (H := Model (2 * d + 1))
  have hb := continuous_cocycleMean hc
  have hint : ∀ t v, ∫ s in (0 : ℝ)..t, c 1 (geodesicFlow d _ s v) =
      c t v + cocycleMean c (geodesicFlow d _ t v) - cocycleMean c v := by
    intro t v
    have h1 := integral_cocycle hc hcadd t v
    simpa only [coverFlow_apply] using h1
  -- the cocycle vanishes on closed orbits
  have hper : ∀ (γ : FundamentalGroup N x₀) v T, 0 < T → geodesicFlow d _ T v = unitDeck γ v →
      c T v = 0 := by
    intro γ v T hT0 hγ
    have h1 : γ⁻¹ ≠ 1 := by
      intro h2
      rw [inv_eq_one.1 h2, unitDeck_one] at hγ
      exact hT0.ne' (geodesicFlow_free hN x₀ hγ)
    have h2 : HasGeodesicLength N x₀ γ⁻¹ T :=
      hasGeodesicLength_of_flow_eq hT0 (by rw [inv_inv]; exact hγ)
    have h3 : τ v 0 = 0 := by
      apply huniq (F v)
      rw [← hτ, geodesicFlow_zero, geodesicFlow_zero]
    have h4 : 0 < τ v T := by
      rw [← h3]
      exact (τ v).strictMono hT0
    have h5 : HasGeodesicLength N' x₀' (Ψ γ⁻¹) (τ v T) :=
      hasGeodesicLength_of_flow_eq h4 (by rw [← hτ, hγ, hFγ, map_inv, inv_inv])
    exact sub_eq_zero.2 (hlen γ⁻¹ h1 T (τ v T) h2 h5)
  -- the time-one value of the cocycle is Hölder continuous
  have hholder : ∀ v, IsHolderWith (n := 2 * d + 1) r (c 1) v := by
    intro v
    have hg : ContMDiff (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) ∞
        (geodesicFlow d (UniversalCover x₀) 1) := by
      have h1 := (isSmoothFlow_coverFlow N x₀).contMDiff_apply 1
      exact h1.congr fun w => (coverFlow_apply N x₀ 1 w).symm
    have h1 : IsHolderWith (n := 2 * d + 1) r (fun w => τ w 1) v := by
      refine isHolderWith_time (isSmoothFlow_coverFlow N' x₀') (y := F)
        (z := fun w => F (geodesicFlow d _ 1 w)) ?_
        (hτc.comp (continuous_const.prodMk continuous_id)).continuousAt F.continuous.continuousAt
        (fun w => by rw [coverFlow_apply, hτ]) (hFr v) ?_
      · intro h0
        have h2 := (isContactForm_canonicalForm d (UniversalCover x₀')).reebVectorField_ne_zero
        exact h2 _ h0
      · exact (hFr (geodesicFlow d _ 1 v)).comp_contMDiffAt hr ((hg v).of_le (by simp))
    obtain ⟨C, U, hU, h2⟩ := h1
    refine ⟨C, U, hU, fun y hy z hz => ?_⟩
    have h3 : c 1 y - c 1 z = τ y 1 - τ z 1 := by
      simp only [c]
      ring
    rw [h3]
    exact h2 y hy z hz
  -- Livšic's theorem on the closed manifold
  obtain ⟨f, hf, hfr⟩ := exists_descend_isHolderWith (fun γ v => hcγ γ 1 v) hr hholder
  have hfint : ∀ t v, ∫ s in (0 : ℝ)..t, f (geodesicFlow d N s (unitProj N x₀ v)) =
      c t v + cocycleMean c (geodesicFlow d _ t v) - cocycleMean c v := by
    intro t v
    rw [← hint]
    simp only [← unitProj_flow, hf]
  obtain ⟨u₀, hu₀, h₀⟩ := exists_livsic_primitive hd hCL hAG hT hL hN hr hfr (by
    intro x T hT0 hx
    obtain ⟨v, rfl⟩ := surjective_unitProj N x₀ x
    rw [← unitProj_flow] at hx
    obtain ⟨γ, hγ⟩ := unitProj_eq_iff.1 hx.symm
    rw [hfint, hper γ v T hT0 hγ.symm, ← hγ, hbγ]
    ring)
  -- the change along the orbits
  obtain ⟨H, hH, hHt⟩ := exists_conjugacy_of_coboundary (φ := coverFlow N x₀)
    (φ' := coverFlow N' x₀') F (τ := τ) (fun v t => by rw [coverFlow_apply, coverFlow_apply, hτ])
    (u := fun v => u₀ (unitProj N x₀ v) - cocycleMean c v)
    ((hu₀.comp (isLocalDiffeomorph_unitProj N x₀).contMDiff.continuous).sub hb) (fun v t => by
      have h1 := h₀ (unitProj N x₀ v) t
      rw [hfint, ← unitProj_flow] at h1
      have h2 : c t v = τ v t - t := rfl
      rw [coverFlow_apply]
      linarith)
  refine ⟨H, fun γ v => ?_, fun t v => ?_⟩
  · rw [hH, hH, coverFlow_apply, coverFlow_apply, unitProj_unitDeck, hbγ, hFγ, unitDeck_flow]
  · rw [← coverFlow_apply, ← coverFlow_apply, hHt]

end ContactRigidity
