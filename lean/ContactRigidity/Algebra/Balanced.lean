-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Algebra.Stat

/-!
# Balanced changes of coordinates and the comparison at one weight

A polynomial `H (σ, u)` in two copies of the variables is balanced of weight `b` if each of its
monomials has weight `b` in `σ` and weight `b` in `u`. It generates a symplectic change of
coordinates that commutes with the dilations. The change acts on both families of potentials,
keeps the stationary value, and moves the terms of weight `b` in a known way.
-/

@[expose] public section

open MvPolynomial
open scoped NNReal

namespace ContactRigidity

variable {ι : Type*} [Fintype ι]

/-- The weight of a monomial. -/
noncomputable def monWeight (w : ι → ℝ≥0) (m : ι →₀ ℕ) : ℝ≥0 := ∑ i, (m i : ℝ≥0) * w i

/-- Only monomials of weight larger than `b` occur. -/
def HigherThan {𝕜 : Type*} [CommRing 𝕜] (w : ι → ℝ≥0) (b : ℝ≥0) (F : MvPolynomial ι 𝕜) : Prop :=
  ∀ m, F.coeff m ≠ 0 → b < monWeight w m

/-- Only monomials of weight at least `b` occur. -/
def AtLeast {𝕜 : Type*} [CommRing 𝕜] (w : ι → ℝ≥0) (b : ℝ≥0) (F : MvPolynomial ι 𝕜) : Prop :=
  ∀ m, F.coeff m ≠ 0 → b ≤ monWeight w m

/-- Every monomial has weight `b` in the first and in the second copy of the variables. -/
def IsBalanced (w : ι → ℝ≥0) (b : ℝ≥0) (H : MvPolynomial (ι ⊕ ι) ℝ) : Prop :=
  ∀ m, H.coeff m ≠ 0 →
    ∑ i, (m (.inl i) : ℝ≥0) * w i = b ∧ ∑ i, (m (.inr i) : ℝ≥0) * w i = b

/-- `H (p, X)`: the first copy is evaluated, the second one stays. -/
noncomputable def evalFst (H : MvPolynomial (ι ⊕ ι) ℝ) (p : ι → ℝ) : MvPolynomial ι ℝ :=
  aeval (Sum.elim (fun i => C (p i)) X) H

/-- `H (X, q)`: the second copy is evaluated, the first one stays. -/
noncomputable def evalSnd (H : MvPolynomial (ι ⊕ ι) ℝ) (q : ι → ℝ) : MvPolynomial ι ℝ :=
  aeval (Sum.elim X (fun i => C (q i))) H

end ContactRigidity
