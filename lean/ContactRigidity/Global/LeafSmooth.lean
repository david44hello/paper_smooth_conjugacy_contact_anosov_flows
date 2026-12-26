-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Global.PlaqueMaps

/-!
# Uniform smoothness along the leaves

The property that a map is smooth along the plaques of a family, with bounds that are uniform in the
plaque, in charts of the source and of the target.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open TauCeti Bundle Metric Set Filter

namespace ContactRigidity

universe u

/-- The map `h` is smooth along the plaques near `p`, on discs of one radius, and for each order all
derivatives in the chart at `h p` are bounded by one constant for all plaques. -/
def LeafSmoothAt {n k : ℕ} {M M' : Type u} [MetricSpace M] [ChartedSpace (Model n) M]
    [MetricSpace M'] [ChartedSpace (Model n) M'] {φ : Flow ℝ M}
    {R : (x : M) → TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x} {p : M}
    (D : PlaqueData φ R p k) (h : M → M') : Prop :=
  ∃ V ∈ 𝓝 p, V ⊆ D.U ∧ ∃ r > 0, r ≤ 1 ∧
    (∀ x ∈ V, ∀ s ∈ ball (0 : Model k) r, h (D.e x s) ∈ (chartAt (Model n) (h p)).source) ∧
    ∀ m : ℕ, ∃ C, ∀ x ∈ V,
      BddDeriv m C (fun s => extChartAt (𝓡 n) (h p) (h (D.e x s))) (ball 0 r)

end ContactRigidity
