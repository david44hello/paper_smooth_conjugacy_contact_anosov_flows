-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Global.LeafBound
public import ContactRigidity.Global.Smoothness
public import ContactRigidity.Global.FormEq

/-!
# Smooth rigidity of time-preserving conjugacies
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open TauCeti Metric Set Filter

namespace ContactRigidity

universe u

section Metric

variable {d : ℕ} {M M' : Type u} [MetricSpace M] [CompactSpace M]
  [ChartedSpace (Model (2 * d + 1)) M] [IsManifold (𝓡 (2 * d + 1)) ∞ M]
  [MetricSpace M'] [CompactSpace M'] [ChartedSpace (Model (2 * d + 1)) M']
  [IsManifold (𝓡 (2 * d + 1)) ∞ M']

/-- A conjugacy with the same time is uniformly smooth along the stable plaques. -/
theorem leafSmoothAt_stable (hSM : StableManifoldTheorem.{u}) (hCL : ClosingLemma.{u})
    (hBLW : SymplecticFiniteJetTheorem) (A : ContactFlow d M) (B : ContactFlow d M') (h : M ≃ₜ M')
    (hconj : ∀ t x, h (A.flow t x) = B.flow t (h x)) (D : ∀ p : M, PlaqueData A.flow A.Ps p d)
    (p : M) : LeafSmoothAt (D p) h := by
  refine ContactFlow.leafSmoothAt_of_periodic B hCL h.continuous hconj D
    (fun q x hx T hT hper m => ?_) p
  obtain ⟨Dx⟩ := exists_plaqueData hSM A x
  exact ContactFlow.contMDiffAt_change_plaque (D q) Dx hx (mem_of_mem_nhds Dx.U_mem) m
    (contMDiffAt_plaque_of_periodic hSM hBLW A B h hconj hT hper Dx m)

/-- A conjugacy with the same time between contact Anosov flows is smooth. -/
theorem contMDiff_conjugacy (hSM : StableManifoldTheorem.{u}) (hCL : ClosingLemma.{u})
    (hBLW : SymplecticFiniteJetTheorem) (hJ : JourneTheorem) (A : ContactFlow d M)
    (B : ContactFlow d M') (h : M ≃ₜ M') (hconj : ∀ t x, h (A.flow t x) = B.flow t (h x)) :
    ContMDiff (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) ∞ h := by
  intro p
  have Ds : ∀ p : M, PlaqueData A.flow A.Ps p d := fun p =>
    Classical.choice (exists_plaqueData hSM A p)
  have key : ∀ R, A.reverse.Ps = R → ∃ Du : ∀ p : M, PlaqueData A.flow.reverse R p d,
      ∀ p, LeafSmoothAt (Du p) h := by
    rintro _ rfl
    have Du : ∀ p : M, PlaqueData A.reverse.flow A.reverse.Ps p d := fun p =>
      Classical.choice (exists_plaqueData hSM A.reverse p)
    exact ⟨Du, leafSmoothAt_stable hSM hCL hBLW A.reverse B.reverse h (reverse_conj hconj) Du⟩
  obtain ⟨Du, hu⟩ := key _ A.reverse_Ps
  exact contMDiffAt_of_leafSmoothAt hJ A B h.continuous hconj (Ds p) (Du p)
    (leafSmoothAt_stable hSM hCL hBLW A B h hconj Ds p) (hu p)

end Metric

theorem metrizableSpace_of_manifold (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (Model n) M] [CompactSpace M] [T2Space M] :
        TopologicalSpace.MetrizableSpace M := by
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact (Model n) M
  exact TopologicalSpace.metrizableSpace_of_t3_secondCountable M

/-- **Theorem 1.1.** Let `α` and `α'` be smooth contact forms on closed manifolds `M` and `M'` of
dimension `2d + 1` with `d ≥ 1`, and suppose that both Reeb flows are Anosov. If a homeomorphism `h`
from `M` to `M'` conjugates the Reeb flows with the same time, then `h` and its inverse are smooth
and `h` pulls `α'` back to `α`.

Four published theorems are hypotheses: the stable manifold theorem for Anosov flows (`hSM`), the
Anosov closing lemma (`hCL`), the theorem of Banyaga, de la Llave and Wayne that finite jets
determine a hyperbolic symplectic germ (`hBLW`), and Journé's regularity lemma (`hJ`). -/
theorem smooth_rigidity (hSM : StableManifoldTheorem.{u}) (hCL : ClosingLemma.{u})
    (hBLW : SymplecticFiniteJetTheorem) (hJ : JourneTheorem)
    {d : ℕ} (hd : 1 ≤ d) {M M' : Type u}
    [TopologicalSpace M] [ChartedSpace (Model (2 * d + 1)) M] [IsManifold (𝓡 (2 * d + 1)) ∞ M]
    [CompactSpace M] [T2Space M]
    [TopologicalSpace M'] [ChartedSpace (Model (2 * d + 1)) M'] [IsManifold (𝓡 (2 * d + 1)) ∞ M']
    [CompactSpace M'] [T2Space M']
    (α : SmoothForm (𝓡 (2 * d + 1)) M ℝ 1) (hα : α.IsContactForm)
    (α' : SmoothForm (𝓡 (2 * d + 1)) M' ℝ 1) (hα' : α'.IsContactForm)
    (hA : IsAnosov α.reebVectorField (reebFlow α hα))
    (hA' : IsAnosov α'.reebVectorField (reebFlow α' hα'))
    (h : M ≃ₜ M') (hconj : ∀ t x, h (reebFlow α hα t x) = reebFlow α' hα' t (h x)) :
    ContMDiff (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) ∞ h ∧
      ContMDiff (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) ∞ h.symm ∧
      ∀ x (v : TangentSpace (𝓡 (2 * d + 1)) x),
        α'.val (h x) ![mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d + 1)) h x v] = α.val x ![v] := by
  have := metrizableSpace_of_manifold (2 * d + 1) M
  have := metrizableSpace_of_manifold (2 * d + 1) M'
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  let : MetricSpace M' := TopologicalSpace.metrizableSpaceMetric M'
  let A : ContactFlow d M := ⟨α, hα, reebFlow α hα, isSmoothFlow_reebFlow hα, Classical.choice hA⟩
  let B : ContactFlow d M' :=
    ⟨α', hα', reebFlow α' hα', isSmoothFlow_reebFlow hα', Classical.choice hA'⟩
  have hconj' : ∀ t x, h.symm (reebFlow α' hα' t x) = reebFlow α hα t (h.symm x) := fun t x => by
    rw [Homeomorph.symm_apply_eq, hconj, Homeomorph.apply_symm_apply]
  have h1 := contMDiff_conjugacy hSM hCL hBLW hJ A B h hconj
  exact ⟨h1, contMDiff_conjugacy hSM hCL hBLW hJ B A h.symm hconj',
      form_eq_of_contMDiff A B h1 hconj⟩

end ContactRigidity
