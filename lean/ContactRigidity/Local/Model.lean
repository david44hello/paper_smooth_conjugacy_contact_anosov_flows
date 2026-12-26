-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContactRigidity.Algebra.Balanced

/-!
# The local model of the return map at a periodic point

Coordinates `(z, s, u)` with contact form `dz - u · ds`. The return map is given by a generating
function `σ · Λ u + h (σ, u)` whose monomials have the same weight in `σ` and in `u`. Plaques of the
strong unstable foliation are Legendrian graphs over `u`, plaques of the strong stable foliation
are Legendrian graphs over `s`.
-/

@[expose] public section

open MvPolynomial Filter Topology
open scoped NNReal

namespace ContactRigidity

/-- The data of a balanced local model with variables indexed by `ι`. -/
structure LocalModel (ι : Type) [Fintype ι] [DecidableEq ι] where
  /-- The rates of contraction. -/
  w : ι → ℝ≥0
  /-- The expansion on the unstable coordinates, read from the new to the old point. -/
  Lam : Matrix ι ι ℝ
  /-- The nonlinear part of the generating function in the variables `(σ, u)`. -/
  h : MvPolynomial (ι ⊕ ι) ℝ
  w_pos : ∀ i, 0 < w i
  Lam_weight : ∀ i j, Lam i j ≠ 0 → w i = w j
  /-- After removing the rates all eigenvalues have modulus one. -/
  Lam_unit : ∀ z : ℂ, ((Matrix.of fun i j => Real.exp (w j) * Lam i j).charpoly.map
    (algebraMap ℝ ℂ)).IsRoot z → ‖z‖ = 1
  h_balanced : ∀ m, h.coeff m ≠ 0 →
    ∑ i, (m (.inl i) : ℝ≥0) * w i = ∑ i, (m (.inr i) : ℝ≥0) * w i
  h_degree : ∀ m, h.coeff m ≠ 0 → 3 ≤ ∑ i, m i

namespace LocalModel

variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : LocalModel ι)

/-- The generating function `σ · Λ u + h (σ, u)`. -/
noncomputable def gen (σ u : ι → ℝ) : ℝ :=
  σ ⬝ᵥ P.Lam.mulVec u + eval (Sum.elim σ u) P.h

/-- The return map sends `(z, σ, υ)` to `(z', s, u)`: `υ = ∂_σ gen`, `s = ∂_u gen`, and the first
coordinate changes by `u · s - gen (σ, u)`. -/
def Step (a b : ℝ × (ι → ℝ) × (ι → ℝ)) : Prop :=
  (∀ i, a.2.2 i = P.Lam.mulVec b.2.2 i + eval (Sum.elim a.2.1 b.2.2) (pderiv (.inl i) P.h)) ∧
  (∀ i, b.2.1 i = P.Lam.transpose.mulVec a.2.1 i +
    eval (Sum.elim a.2.1 b.2.2) (pderiv (.inr i) P.h)) ∧
  b.1 = a.1 + b.2.2 ⬝ᵥ b.2.1 - P.gen a.2.1 b.2.2

end LocalModel

/-- A function germ at `0` with its gradient and its Taylor polynomial of order `N`. -/
structure PotentialGerm (ι : Type) [Fintype ι] (N : ℕ) where
  /-- The potential. -/
  val : (ι → ℝ) → ℝ
  /-- Its gradient. -/
  grad : (ι → ℝ) → ι → ℝ
  /-- Its Taylor polynomial. -/
  jet : MvPolynomial ι ℝ
  hasGrad : ∀ᶠ y in 𝓝 0, HasFDerivAt val (∑ i, grad y i • ContinuousLinearMap.proj (R := ℝ) i) y
  grad_lipschitz : ∃ K, ∀ᶠ p in 𝓝 (0 : (ι → ℝ) × (ι → ℝ)),
    ‖grad p.1 - grad p.2‖ ≤ K * ‖p.1 - p.2‖
  val_zero : val 0 = 0
  jet_zero : constantCoeff jet = 0
  val_jet : (fun y => val y - eval y jet) =O[𝓝 0] fun y => ‖y‖ ^ (N + 1)
  grad_jet : ∀ i, (fun y => grad y i - eval y (pderiv i jet)) =O[𝓝 0] fun y => ‖y‖ ^ N

/-- `Linked P r F G ρ k τ`: a point of the unstable plaque with potential `F`, whose graph
coordinate is at most `ρ`, stays for `k` returns in the ball of radius `r` and arrives, after the
additional time `τ`, on the stable plaque with potential `G`, at graph coordinate at most `ρ`. -/
def Linked {ι : Type} [Fintype ι] [DecidableEq ι] (P : LocalModel ι) (r : ℝ) {N : ℕ}
    (F G : PotentialGerm ι N) (ρ : ℝ) (k : ℕ) (τ : ℝ) : Prop :=
  ∃ c : ℕ → ℝ × (ι → ℝ) × (ι → ℝ),
    (∀ j < k, P.Step (c j) (c (j + 1))) ∧ (∀ j ≤ k, ‖(c j).2‖ ≤ r) ∧
    ‖(c 0).2.2‖ ≤ ρ ∧ (c 0).2.1 = F.grad (c 0).2.2 ∧
    (c 0).1 = (c 0).2.2 ⬝ᵥ (c 0).2.1 - F.val (c 0).2.2 ∧
    ‖(c k).2.1‖ ≤ ρ ∧ (c k).2.2 = G.grad (c k).2.1 ∧ (c k).1 + τ = G.val (c k).2.1

end ContactRigidity
