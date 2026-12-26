-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Algebra.Balanced

/-!
# Families of vectors that fill a neighbourhood of zero
-/

@[expose] public section

open MvPolynomial
open scoped NNReal

namespace ContactRigidity

/-- The values of `P` contain a neighbourhood of zero. -/
def IsRich {ι 𝔭 : Type*} (P : 𝔭 → ι → ℝ) : Prop :=
  ∃ ε > 0, ∀ v : ι → ℝ, (∀ i, |v i| < ε) → ∃ x, P x = v

end ContactRigidity
