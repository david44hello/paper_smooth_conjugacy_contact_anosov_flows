-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Local.Model
public import ContactRigidity.Defs.Anosov

/-!
# The balanced normal form of a hyperbolic symplectic germ

A smooth symplectic germ whose linear part contracts `ℝᵈ × 0` and expands `0 × ℝᵈ` is conjugate, by
a symplectic germ of any prescribed finite regularity, to a balanced local model.
-/

@[expose] public section

open MvPolynomial Filter Topology
open scoped NNReal ContDiff

namespace ContactRigidity

/-- Coordinates of a vector of `ℝᵈ`. -/
def crd {d : ℕ} (v : Model d) : Fin d → ℝ := fun i => v i

/-- The plane part of the local model: `(σ, υ)` goes to `(s, u)`. -/
def LocalModel.PlaneStep {d : ℕ} (P : LocalModel (Fin d)) (a b : Model d × Model d) : Prop :=
  (∀ i, a.2 i = P.Lam.mulVec (crd b.2) i +
    eval (Sum.elim (crd a.1) (crd b.2)) (pderiv (.inl i) P.h)) ∧
  ∀ i, b.1 i = P.Lam.transpose.mulVec (crd a.1) i +
    eval (Sum.elim (crd a.1) (crd b.2)) (pderiv (.inr i) P.h)

end ContactRigidity
