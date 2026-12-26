-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TauCeti.AlgebraicTopology.UniversalCover.Countable
public import TauCeti.Geometry.Contact.Flow
public import TauCeti.Geometry.Contact.Pullback
public import TauCeti.Geometry.Contact.Volume
public import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
public import TauCeti.Geometry.Manifold.Riemannian.Covering.Universal
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.Topology
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Cogeodesic
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Lift
public import TauCeti.Geometry.Symplectic.Manifold.LiouvilleMeasure.Prod
public import TauCeti.Topology.FiberBundle.Countable
public import TauCeti.Topology.FiberBundle.Separation

/-!
# Smooth rigidity of contact Anosov flows: the statements

This file states Theorem 1.1 and Corollary 6.1 of the paper with all definitions that they use. It
imports only Tau Ceti and, through it, Mathlib. The two main theorems stand at the end with open
proofs. The library `ContactRigidity` proves them. The definitions are those of
`ContactRigidity/Defs/Basic.lean`, in this order.

1. Reeb flows and Anosov flows on closed manifolds.
2. The four published theorems that Theorem 1.1 takes as hypotheses.
3. The unit bundle of a Riemannian manifold, its canonical contact form and the geodesic flow.
4. Closed Riemannian manifolds, their universal covers, lengths of closed geodesics, and the space
   of oriented geodesics with its reduced two-form.
5. The four published theorems on geodesic flows that Corollary 6.1 takes in addition.
6. The conclusion and the hypothesis of Corollary 6.1.

The main theorems take the published theorems as hypotheses. The few lemmas in this file only show
that the definitions make sense. They are proved here.
-/

@[expose] public section

namespace ContactRigidity

universe u

/-! ### Reeb flows and Anosov flows -/

noncomputable section AnosovFlows

open scoped Manifold ContDiff Topology
open TauCeti Bundle

/-- The model space `ℝⁿ`. -/
abbrev Model (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

section Flow

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]

/-- `φ` is a smooth flow with generator `X`. -/
structure IsSmoothFlow (X : (x : M) → TangentSpace (𝓡 n) x) (φ : Flow ℝ M) : Prop where
  smooth : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ fun p : ℝ × M => φ p.1 p.2
  integral : ∀ x, IsMIntegralCurve (fun t => φ t x) X

/-- The data of a hyperbolic splitting for a flow `φ` with generator `X`: a continuous Riemannian
metric, continuous invariant projections onto the stable and the unstable bundle, and positive
constants `C` and `rate`. The generator has no zero. The two bundles and the line of the generator
are independent and span the tangent space. Vectors in the stable bundle contract exponentially in
positive time, vectors in the unstable bundle in negative time. -/
structure HyperbolicSplitting [IsManifold (𝓡 n) 1 M] (X : (x : M) → TangentSpace (𝓡 n) x)
    (φ : Flow ℝ M) where
  /-- The metric that measures contraction. -/
  metric : ContinuousRiemannianMetric (Model n) (fun x : M => TangentSpace (𝓡 n) x)
  /-- The projection onto the stable bundle. -/
  Ps : (x : M) → TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x
  /-- The projection onto the unstable bundle. -/
  Pu : (x : M) → TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x
  /-- The constant in front of the exponential. -/
  C : ℝ
  /-- The rate. -/
  rate : ℝ
  C_pos : 0 < C
  rate_pos : 0 < rate
  continuous_Ps : Continuous fun x : M =>
    TotalSpace.mk' (Model n →L[ℝ] Model n)
      (E := fun x : M => TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x) x (Ps x)
  continuous_Pu : Continuous fun x : M =>
    TotalSpace.mk' (Model n →L[ℝ] Model n)
      (E := fun x : M => TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x) x (Pu x)
  Ps_idem : ∀ x v, Ps x (Ps x v) = Ps x v
  Pu_idem : ∀ x v, Pu x (Pu x v) = Pu x v
  Ps_Pu : ∀ x v, Ps x (Pu x v) = 0
  Pu_Ps : ∀ x v, Pu x (Ps x v) = 0
  Ps_gen : ∀ x, Ps x (X x) = 0
  Pu_gen : ∀ x, Pu x (X x) = 0
  gen_ne_zero : ∀ x, X x ≠ 0
  span : ∀ x v, ∃ c : ℝ, v = Ps x v + c • X x + Pu x v
  Ps_inv : ∀ t x v, mfderiv (𝓡 n) (𝓡 n) (φ t) x (Ps x v) =
    Ps (φ t x) (mfderiv (𝓡 n) (𝓡 n) (φ t) x v)
  Pu_inv : ∀ t x v, mfderiv (𝓡 n) (𝓡 n) (φ t) x (Pu x v) =
    Pu (φ t x) (mfderiv (𝓡 n) (𝓡 n) (φ t) x v)
  contract_s : ∀ t, 0 ≤ t → ∀ x v,
    √(metric.inner (φ t x) (mfderiv (𝓡 n) (𝓡 n) (φ t) x (Ps x v))
        (mfderiv (𝓡 n) (𝓡 n) (φ t) x (Ps x v))) ≤
      C * Real.exp (-(rate * t)) * √(metric.inner x (Ps x v) (Ps x v))
  contract_u : ∀ t, 0 ≤ t → ∀ x v,
    √(metric.inner (φ (-t) x) (mfderiv (𝓡 n) (𝓡 n) (φ (-t)) x (Pu x v))
        (mfderiv (𝓡 n) (𝓡 n) (φ (-t)) x (Pu x v))) ≤
      C * Real.exp (-(rate * t)) * √(metric.inner x (Pu x v) (Pu x v))

/-- A smooth flow `φ` with generator `X` is **Anosov** if it has a hyperbolic splitting. Smoothness
is the separate condition `IsSmoothFlow X φ`. Every statement about Anosov flows below assumes it or
is about a Reeb flow, which is smooth. -/
def IsAnosov [IsManifold (𝓡 n) 1 M] (X : (x : M) → TangentSpace (𝓡 n) x) (φ : Flow ℝ M) : Prop :=
  Nonempty (HyperbolicSplitting X φ)

end Flow

section Reeb

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [T2Space M]

omit [CompactSpace M] [T2Space M] in
/-- The Reeb field of a contact form is continuously differentiable. -/
theorem reeb_contMDiff_one {α : SmoothForm (𝓡 n) M ℝ 1} (hα : α.IsContactForm) :
    ContMDiff (𝓡 n) (𝓡 n).tangent 1
      (fun x => (⟨x, α.reebVectorField x⟩ : TangentBundle (𝓡 n) M)) :=
  hα.contMDiff_reebVectorField.of_le (by simp)

/-- The Reeb flow of a contact form on a closed manifold. -/
def reebFlow (α : SmoothForm (𝓡 n) M ℝ 1) (hα : α.IsContactForm) : Flow ℝ M :=
  globalFlow α.reebVectorField (reeb_contMDiff_one hα)
    (isCompleteVectorField_of_compactSpace (reeb_contMDiff_one hα))

end Reeb

end AnosovFlows

/-! ### Published theorems for Theorem 1.1 -/

noncomputable section PublishedTheorems

open scoped Manifold ContDiff Topology
open Metric Set Filter

/-- A family of plaques near `x₀`, written in the chart at `x₀` as graphs over a fixed
`k`-dimensional direction: for `x` in `U` the map `e x` is smooth on the unit ball with `e x 0 = x`,
a fixed linear map `Q` reads off the parameter, and all derivatives in the parameter depend
continuously on the centre and the parameter. -/
structure IsPlaqueFamily {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
    (x₀ : M) (U : Set M) (k : ℕ) (e : M → Model k → M) (Q : Model n →L[ℝ] Model k) : Prop where
  centre : ∀ x ∈ U, e x 0 = x
  mem_source : ∀ x ∈ U, ∀ s ∈ ball (0 : Model k) 1, e x s ∈ (chartAt (Model n) x₀).source
  graph : ∀ x ∈ U, ∀ s ∈ ball (0 : Model k) 1,
    Q (extChartAt (𝓡 n) x₀ (e x s)) = Q (extChartAt (𝓡 n) x₀ x) + s
  smooth : ∀ x ∈ U, ContDiffOn ℝ ∞ (fun s => extChartAt (𝓡 n) x₀ (e x s)) (ball 0 1)
  continuous_deriv : ∀ i : ℕ, ContinuousOn
    (fun p : M × Model k => iteratedFDeriv ℝ i (fun s => extChartAt (𝓡 n) x₀ (e p.1 s)) p.2)
    (U ×ˢ ball 0 1)

/-- **Stable manifold theorem for Anosov flows.** The local strong stable manifolds of a smooth
Anosov flow on a closed manifold are smooth plaques tangent to the stable bundle. All their
derivatives depend continuously on the centre. The plaques consist of the points whose forward orbit
stays close and is asymptotic with the same time. The unstable statement is the one for reversed
time. Sources: Fisher and Hasselblatt, *Hyperbolic flows*, Theorem 6.1.1, for the plaques with
continuous dependence in the `C^1` topology. Hirsch and Pugh, *Stable manifolds and hyperbolic
sets*, Proc. Sympos. Pure Math. 14 (1970), 133-164, for continuous dependence with all derivatives,
as stated by Hurder and Katok, *Publ. Math. IHÉS* 72 (1990), page 10. Section 5.1 of the paper
recalls an argument for it. -/
def StableManifoldTheorem : Prop :=
  ∀ (n : ℕ) (M : Type u) [MetricSpace M] [CompactSpace M] [ChartedSpace (Model n) M]
    [IsManifold (𝓡 n) ∞ M] (X : (x : M) → TangentSpace (𝓡 n) x) (φ : Flow ℝ M),
    IsSmoothFlow X φ → ∀ (S : HyperbolicSplitting X φ) (x₀ : M),
    ∃ U ∈ 𝓝 x₀, ∃ (k : ℕ) (e : M → Model k → M) (Q : Model n →L[ℝ] Model k),
      IsPlaqueFamily (n := n) x₀ U k e Q ∧
      (∀ x ∈ U, ∀ s ∈ ball (0 : Model k) 1,
        range (mfderiv (𝓡 k) (𝓡 n) (e x) s) = range (S.Ps (e x s))) ∧
      (∀ x ∈ U, ∀ s ∈ ball (0 : Model k) 1,
        Tendsto (fun t => dist (φ t x) (φ t (e x s))) atTop (𝓝 0)) ∧
      (∀ ε > 0, ∃ r > 0, ∀ x ∈ U, ∀ s : Model k, ‖s‖ < r → ∀ t, 0 ≤ t →
        dist (φ t x) (φ t (e x s)) ≤ ε) ∧
      ∀ r > 0, ∃ δ > 0, ∀ x ∈ U, ∀ y, (∀ t, 0 ≤ t → dist (φ t x) (φ t y) ≤ δ) →
        Tendsto (fun t => dist (φ t x) (φ t y)) atTop (𝓝 0) → ∃ s : Model k, ‖s‖ < r ∧ e x s = y

/-- **Anosov closing lemma** (Fisher and Hasselblatt, *Hyperbolic flows*, Theorem 5.3.10), for the
periodic pseudo-orbit that repeats one orbit segment of a smooth Anosov flow on a closed manifold.
For every `ε > 0` there is a `δ > 0` such that a point that returns `δ`-close to itself after a time
`T ≥ 1` has a periodic point at distance less than `ε`. -/
def ClosingLemma : Prop :=
  ∀ (n : ℕ) (M : Type u) [MetricSpace M] [CompactSpace M] [ChartedSpace (Model n) M]
    [IsManifold (𝓡 n) ∞ M] (X : (x : M) → TangentSpace (𝓡 n) x) (φ : Flow ℝ M),
    IsSmoothFlow X φ → IsAnosov X φ → ∀ ε > 0, ∃ δ > 0, ∀ (x : M) (T : ℝ), 1 ≤ T →
      dist (φ T x) x < δ → ∃ (y : M) (T' : ℝ), 0 < T' ∧ φ T' y = y ∧ dist x y < ε

/-- The standard symplectic form `∑ ds_i ∧ du_i` on `ℝᵈ × ℝᵈ`. -/
def stdSymp {d : ℕ} (v v' : Model d × Model d) : ℝ :=
  inner ℝ v.1 v'.2 - inner ℝ v'.1 v.2

/-- A map of `ℝᵈ × ℝᵈ` that preserves the standard symplectic form near `0`. -/
def IsSymplecticAtZero {d : ℕ} (f : Model d × Model d → Model d × Model d) : Prop :=
  ∀ᶠ z in 𝓝 0, ∀ v v', stdSymp (fderiv ℝ f z v) (fderiv ℝ f z v') = stdSymp v v'

/-- **Finite jets determine a hyperbolic symplectic germ** (Banyaga, de la Llave and Wayne, *J.
Geom. Anal.* 6 (1996), main theorem for diffeomorphisms, symplectic case). Let `f` be a smooth
symplectic germ that fixes `0` and has a hyperbolic linear part. For every `ℓ ≥ 1` there is an order
`k` such that each smooth symplectic germ that fixes `0` and has the same derivatives through order
`k` is conjugate to `f` by a symplectic germ of class `C^ℓ` that is tangent to the identity. The
source states this for germs of class `C^r` with `k < r - 1`. The condition `ContDiffAt ℝ ∞ f 0`
gives such a germ for each `r`. -/
def SymplecticFiniteJetTheorem : Prop :=
  ∀ (d : ℕ) (f : Model d × Model d → Model d × Model d), f 0 = 0 → ContDiffAt ℝ ∞ f 0 →
    IsSymplecticAtZero f →
    (∀ z : ℂ, ((LinearMap.charpoly (fderiv ℝ f 0 : Model d × Model d →ₗ[ℝ] _)).map
      (algebraMap ℝ ℂ)).IsRoot z → ‖z‖ ≠ 1) →
    ∀ ℓ : ℕ, 1 ≤ ℓ → ∃ k : ℕ, ∀ g : Model d × Model d → Model d × Model d, g 0 = 0 →
      ContDiffAt ℝ ∞ g 0 → IsSymplecticAtZero g →
      (∀ i ≤ k, iteratedFDeriv ℝ i g 0 = iteratedFDeriv ℝ i f 0) →
      ∃ ψ : Model d × Model d → Model d × Model d, ψ 0 = 0 ∧ ContDiffAt ℝ ℓ ψ 0 ∧
        fderiv ℝ ψ 0 = ContinuousLinearMap.id ℝ _ ∧ IsSymplecticAtZero ψ ∧
        ∀ᶠ z in 𝓝 0, f (ψ z) = ψ (g z)

/-- A compatible family of smooth immersed plaques centred at the points of `U`. All derivatives in
the parameter are jointly continuous in the centre and the parameter. A plaque with its centre on
another plaque lies in that plaque near the centre. -/
structure IsFoliationFamily {n : ℕ} (U : Set (Model n)) (k : ℕ) (e : Model n → Model k → Model n) :
    Prop where
  centre : ∀ x ∈ U, e x 0 = x
  smooth : ∀ x ∈ U, ContDiffOn ℝ ∞ (e x) (ball 0 1)
  immersion : ∀ x ∈ U, ∀ s ∈ ball (0 : Model k) 1, Function.Injective (fderiv ℝ (e x) s)
  continuous_deriv : ∀ i : ℕ, ContinuousOn
    (fun p : Model n × Model k => iteratedFDeriv ℝ i (e p.1) p.2) (U ×ˢ ball 0 1)
  compat : ∀ x ∈ U, ∀ s ∈ ball (0 : Model k) 1, e x s ∈ U →
    ∀ᶠ s' in 𝓝 (0 : Model k), e (e x s) s' ∈ e x '' ball 0 1

/-- **Journé's regularity lemma** (*Rev. Mat. Iberoamericana* 4 (1988), p. 187). Let two continuous
families of smooth plaques on an open set of `ℝⁿ` have complementary tangent spaces. A continuous
function that is smooth along the plaques of both families, with uniform bounds for the derivatives
of each order, is smooth. -/
def JourneTheorem : Prop :=
  ∀ (n a b : ℕ) (U : Set (Model n)), IsOpen U → ∀ (e₁ : Model n → Model a → Model n)
    (e₂ : Model n → Model b → Model n), IsFoliationFamily U a e₁ → IsFoliationFamily U b e₂ →
    (∀ x ∈ U, IsCompl (LinearMap.range (fderiv ℝ (e₁ x) 0 : Model a →ₗ[ℝ] Model n))
      (LinearMap.range (fderiv ℝ (e₂ x) 0 : Model b →ₗ[ℝ] Model n))) →
    ∀ f : Model n → ℝ, ContinuousOn f U →
      (∀ x ∈ U, ContDiffOn ℝ ∞ (f ∘ e₁ x) (ball 0 1)) →
      (∀ x ∈ U, ContDiffOn ℝ ∞ (f ∘ e₂ x) (ball 0 1)) →
      (∀ i : ℕ, ∃ C, ∀ x ∈ U, ∀ s ∈ ball (0 : Model a) 1, ‖iteratedFDeriv ℝ i (f ∘ e₁ x) s‖ ≤ C) →
      (∀ i : ℕ, ∃ C, ∀ x ∈ U, ∀ s ∈ ball (0 : Model b) 1, ‖iteratedFDeriv ℝ i (f ∘ e₂ x) s‖ ≤ C) →
      ContDiffOn ℝ ∞ f U

end PublishedTheorems

/-! ### The unit bundle and the geodesic flow

The metric identifies unit tangent vectors with unit covectors. We use the bundle `S*M` of unit
covectors with the restriction `α` of the Liouville form `p dq`. Under the identification
`v ↦ g(v, ·)` this is the form `α(v)(Z) = g(v, dπ Z)` on the unit tangent bundle. Its Reeb flow is
the geodesic flow with unit speed. -/

noncomputable section UnitBundles

open scoped Manifold ContDiff Topology
open TauCeti Bundle Module

/-- The unit bundle has dimension `2d + 1`. -/
theorem finrank_unitModel (d : ℕ) :
    finrank ℝ (Model (d + 1) × (Model (d + 1) →L[ℝ] ℝ)) - 1 = 2 * d + 1 := by
  have h1 : finrank ℝ (Model (d + 1) →L[ℝ] ℝ) = d + 1 := by
    have h2 := (LinearMap.toContinuousLinearMap :
      (Model (d + 1) →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (Model (d + 1) →L[ℝ] ℝ)).finrank_eq
    rw [← h2, Module.finrank_linearMap, finrank_euclideanSpace_fin, Module.finrank_self, mul_one]
  rw [Module.finrank_prod, h1, finrank_euclideanSpace_fin, two_mul]
  exact Nat.add_right_comm d 1 d

/-- The model space of the unit bundle, as a Euclidean space. -/
def unitModelEquiv (d : ℕ) :
    (Fin (finrank ℝ (Model (d + 1) × (Model (d + 1) →L[ℝ] ℝ)) - 1) → ℝ) ≃L[ℝ] Model (2 * d + 1) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_fin_fun, finrank_euclideanSpace_fin, finrank_unitModel d])

variable (d : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Model (d + 1)) M]
  [IsManifold (𝓡 (d + 1)) ∞ M] [RiemannianBundle (fun x : M => TangentSpace (𝓡 (d + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡 (d + 1)) ∞ (Model (d + 1))
    (fun x : M => TangentSpace (𝓡 (d + 1)) x)]

/-- The bundle of unit covectors of a Riemannian manifold of dimension `d + 1`. -/
def UnitBundle : Type _ := CotangentBundle.cosphereBundle (𝓡 (d + 1)) M

/-- The topology of the unit bundle, as a subspace of the cotangent bundle. -/
instance UnitBundle.instTopologicalSpace : TopologicalSpace (UnitBundle d M) :=
  inferInstanceAs (TopologicalSpace (CotangentBundle.cosphereBundle (𝓡 (d + 1)) M))

/-- The charts of the unit bundle. -/
instance UnitBundle.instChartedSpace : ChartedSpace (Model (2 * d + 1)) (UnitBundle d M) :=
  (unitModelEquiv d).toDiffeomorph.toHomeomorph.chartedSpaceComp
    (CotangentBundle.cosphereBundle (𝓡 (d + 1)) M)

/-- The unit bundle is a smooth manifold. -/
instance UnitBundle.instIsManifold : IsManifold (𝓡 (2 * d + 1)) ∞ (UnitBundle d M) :=
  (unitModelEquiv d).toDiffeomorph.isManifold_chartedSpaceComp
    (CotangentBundle.cosphereBundle (𝓡 (d + 1)) M)

/-- The unit bundle of a Hausdorff manifold is Hausdorff. -/
instance UnitBundle.instT2Space [T2Space M] : T2Space (UnitBundle d M) :=
  haveI : T2Space (CotangentBundle (𝓡 (d + 1)) M) := TauCeti.FiberBundle.t2Space_totalSpace
  show T2Space (Subtype (· ∈ CotangentBundle.cosphereBundle (𝓡 (d + 1)) M)) from inferInstance

/-- The unit bundle of a compact manifold is compact. -/
instance UnitBundle.instCompactSpace [CompactSpace M] : CompactSpace (UnitBundle d M) :=
  haveI : IsContMDiffRiemannianBundle (𝓡 (d + 1)) 0 (Model (d + 1))
      (fun x : M => TangentSpace (𝓡 (d + 1)) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  isCompact_iff_compactSpace.1 (CotangentBundle.isCompact_cosphereBundle (I := 𝓡 (d + 1)) (M := M))

variable {d M}

/-- A unit covector as a point of the cotangent bundle. -/
def UnitBundle.val (v : UnitBundle d M) : CotangentBundle (𝓡 (d + 1)) M := Subtype.val v

/-- The foot point of a unit covector. -/
def UnitBundle.foot (v : UnitBundle d M) : M := v.val.proj

variable (d M)

/-- The inclusion of the unit bundle into the cotangent bundle is smooth. -/
theorem UnitBundle.contMDiff_val : ContMDiff (𝓡 (2 * d + 1))
    ((𝓡 (d + 1)).prod 𝓘(ℝ, Model (d + 1) →L[ℝ] ℝ)) ∞ (UnitBundle.val (d := d) (M := M)) :=
  ((unitModelEquiv d).toDiffeomorph.contMDiff_chartedSpaceComp_left_iff (n := ∞)
    (M := CotangentBundle.cosphereBundle (𝓡 (d + 1)) M)).2
    CotangentBundle.isSmoothEmbedding_coe_cosphereBundle.contMDiff

/-- The canonical contact form `p dq` on the unit bundle. -/
def canonicalForm : SmoothForm (𝓡 (2 * d + 1)) (UnitBundle d M) ℝ 1 :=
  SmoothForm.mpullback UnitBundle.val (UnitBundle.contMDiff_val d M)
    (CotangentBundle.liouvilleForm (𝓡 (d + 1)) M)

/-- The identity between the unit bundle and the unit cosphere bundle, which differ in the model
space only. -/
def unitDiffeomorph : UnitBundle d M ≃ₘ^∞⟮𝓡 (2 * d + 1),
    𝓘(ℝ, Fin (finrank ℝ (Model (d + 1) × (Model (d + 1) →L[ℝ] ℝ)) - 1) → ℝ)⟯
      CotangentBundle.cosphereBundle (𝓡 (d + 1)) M :=
  (unitModelEquiv d).toDiffeomorph.chartedSpaceCompDiffeomorph
    (CotangentBundle.cosphereBundle (𝓡 (d + 1)) M)

/-- The identity map does not change the covector. -/
theorem coe_unitDiffeomorph (v : UnitBundle d M) :
    (unitDiffeomorph d M v : CotangentBundle (𝓡 (d + 1)) M) = v.val :=
  congrArg Subtype.val (congrFun ((unitModelEquiv d).toDiffeomorph.coe_chartedSpaceCompDiffeomorph
    (CotangentBundle.cosphereBundle (𝓡 (d + 1)) M)) v)

/-- The canonical form is the form of the unit cosphere bundle. -/
theorem canonicalForm_eq : canonicalForm d M =
    SmoothForm.mpullback (unitDiffeomorph d M) (unitDiffeomorph d M).contMDiff
      (SmoothForm.mpullback Subtype.val
        CotangentBundle.isSmoothEmbedding_coe_cosphereBundle.contMDiff
        (CotangentBundle.liouvilleForm (𝓡 (d + 1)) M)) := by
  have h1 : (Subtype.val : CotangentBundle.cosphereBundle (𝓡 (d + 1)) M → _) ∘
      unitDiffeomorph d M = UnitBundle.val := funext (coe_unitDiffeomorph d M)
  have h2 := SmoothForm.mpullback_comp (F := ℝ) (k := 1)
    (unitDiffeomorph d M) (Subtype.val : CotangentBundle.cosphereBundle (𝓡 (d + 1)) M → _)
    (unitDiffeomorph d M).contMDiff CotangentBundle.isSmoothEmbedding_coe_cosphereBundle.contMDiff
  rw [← LinearMap.comp_apply, ← h2]
  simp only [h1]
  rfl

/-- The canonical form is a contact form. -/
theorem isContactForm_canonicalForm : (canonicalForm d M).IsContactForm := by
  rw [canonicalForm_eq]
  exact CotangentBundle.isContactForm_mpullback_liouvilleForm_cosphereBundle.mpullback _ _
    fun v => ((unitDiffeomorph d M).isLocalDiffeomorph.isInvertible_mfderiv (by simp) v).bijective

/-- The geodesic flow on the unit bundle: the maximal flow of the Reeb field of the canonical form.
On a closed manifold and on its universal cover, the two cases in which it is used, it is defined
for all times. -/
def geodesicFlow (t : ℝ) (v : UnitBundle d M) : UnitBundle d M :=
  flowOf (canonicalForm d M).reebVectorField t v

end UnitBundles

/-! ### Closed Riemannian manifolds and marked lengths

The fundamental group acts on the universal cover by isometries. We define the maps that the
covering projection and the deck transformations induce on the unit bundles, the length of a closed
geodesic in a free homotopy class, and the space of oriented geodesics. -/

noncomputable section ClosedManifolds

open scoped Manifold ContDiff Topology TauCeti
open TauCeti Bundle Module Set MeasureTheory

/-- A closed connected smooth Riemannian manifold of dimension `d + 1`. -/
structure ClosedManifold (d : ℕ) where
  /-- The underlying space. -/
  carrier : Type u
  [topology : TopologicalSpace carrier]
  [charted : ChartedSpace (Model (d + 1)) carrier]
  [smooth : IsManifold (𝓡 (d + 1)) ∞ carrier]
  [compact : CompactSpace carrier]
  [hausdorff : T2Space carrier]
  [connected : ConnectedSpace carrier]
  [metric : RiemannianBundle (fun x : carrier => TangentSpace (𝓡 (d + 1)) x)]
  [metric_smooth : IsContMDiffRiemannianBundle (𝓡 (d + 1)) ∞ (Model (d + 1))
    (fun x : carrier => TangentSpace (𝓡 (d + 1)) x)]

namespace ClosedManifold

variable {d : ℕ}

/-- A closed manifold is used as a type. -/
instance instCoeSort : CoeSort (ClosedManifold.{u} d) (Type u) := ⟨carrier⟩

attribute [instance] topology charted smooth compact hausdorff connected metric metric_smooth

/-- A closed manifold is locally path connected. -/
instance instLocallyPathConnectedSpace (N : ClosedManifold.{u} d) : LocallyPathConnectedSpace N :=
  (𝓡 (d + 1)).locallyPathConnectedSpace_of_chartedSpace N

/-- A closed manifold is semilocally simply connected, so it has a universal cover. -/
instance instSemilocallySimplyConnectedSpace (N : ClosedManifold.{u} d) :
    SemilocallySimplyConnectedSpace N :=
  (𝓡 (d + 1)).semilocallySimplyConnectedSpace N

/-- A smooth manifold is a manifold of class `C^1`. -/
instance instIsManifoldOne (N : ClosedManifold.{u} d) : IsManifold (𝓡 (d + 1)) 1 N :=
  IsManifold.of_le (n := ∞) (by simp)

/-- A smooth manifold is a manifold of class `C^2`. -/
instance instIsManifoldTwo (N : ClosedManifold.{u} d) : IsManifold (𝓡 (d + 1)) 2 N :=
  IsManifold.of_le (n := ∞) (by simp)

/-- A smooth metric is a metric of class `C^1`. -/
instance instMetricOne (N : ClosedManifold.{u} d) :
    IsContMDiffRiemannianBundle (𝓡 (d + 1)) 1 (Model (d + 1))
    (fun x : N => TangentSpace (𝓡 (d + 1)) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

/-- A smooth metric is a metric of class `C^2`. -/
instance instMetricTwo (N : ClosedManifold.{u} d) :
    IsContMDiffRiemannianBundle (𝓡 (d + 1)) 2 (Model (d + 1))
    (fun x : N => TangentSpace (𝓡 (d + 1)) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

/-- A smooth metric is continuous. -/
instance instMetricContinuous (N : ClosedManifold.{u} d) :
    IsContinuousRiemannianBundle (Model (d + 1))
    (fun x : N => TangentSpace (𝓡 (d + 1)) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 (d + 1)) (n := 1)

/-- All sectional curvatures are negative. -/
def NegativelyCurved (N : ClosedManifold.{u} d) : Prop :=
  ∀ (x : N) (v w : TangentSpace (𝓡 (d + 1)) x), LinearIndependent ℝ ![v, w] →
    (CovariantDerivative.leviCivitaConnection (𝓡 (d + 1)) N).sectionalCurvature
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 (d + 1))) x v w < 0

/-- The Riemannian volume of the manifold. -/
def volume (N : ClosedManifold.{u} d) : ENNReal :=
  letI : MeasurableSpace N := borel N
  haveI : BorelSpace N := ⟨rfl⟩
  riemannianVolume (𝓡 (d + 1)) N univ

end ClosedManifold

section UnitMap

variable {d : ℕ} {M M' : Type*} [TopologicalSpace M] [ChartedSpace (Model (d + 1)) M]
  [IsManifold (𝓡 (d + 1)) ∞ M] [RiemannianBundle (fun x : M => TangentSpace (𝓡 (d + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡 (d + 1)) ∞ (Model (d + 1))
    (fun x : M => TangentSpace (𝓡 (d + 1)) x)]
  [TopologicalSpace M'] [ChartedSpace (Model (d + 1)) M']
  [IsManifold (𝓡 (d + 1)) ∞ M'] [RiemannianBundle (fun x : M' => TangentSpace (𝓡 (d + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡 (d + 1)) ∞ (Model (d + 1))
    (fun x : M' => TangentSpace (𝓡 (d + 1)) x)]

omit [IsContMDiffRiemannianBundle (𝓡 (d + 1)) ∞ (Model (d + 1))
    (fun x : M => TangentSpace (𝓡 (d + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡 (d + 1)) ∞ (Model (d + 1))
    (fun x : M' => TangentSpace (𝓡 (d + 1)) x)] in
/-- The cotangent map of a local isometry preserves the norms of covectors. -/
theorem norm_snd_cotangent {f : M → M'} (hf : IsLocalRiemannianIsometry (𝓡 (d + 1)) (𝓡 (d + 1)) f)
    (z : CotangentBundle (𝓡 (d + 1)) M) :
    ‖(IsLocalDiffeomorph.cotangent (hf.isLocalDiffeomorph (n := ∞) (by simp) le_rfl) z).snd‖ =
      ‖z.snd‖ := by
  set hl := hf.isLocalDiffeomorph (n := ∞) (by simp) le_rfl
  obtain ⟨e, he⟩ := hf.exists_linearIsometryEquiv_eq_mfderiv z.proj
  rw [IsLocalDiffeomorph.cotangent_apply, ← z.snd.opNorm_comp_linearIsometryEquiv e.symm]
  congr 1
  ext w
  obtain ⟨u, rfl⟩ := e.surjective w
  have h4 := (hl z.proj).mfderivToContinuousLinearEquiv_symm_mfderiv_apply (by simp) u
  rw [← he u] at h4
  exact congrArg z.snd (h4.trans (e.symm_apply_apply u).symm)

omit [IsContMDiffRiemannianBundle (𝓡 (d + 1)) ∞ (Model (d + 1))
    (fun x : M => TangentSpace (𝓡 (d + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡 (d + 1)) ∞ (Model (d + 1))
    (fun x : M' => TangentSpace (𝓡 (d + 1)) x)] in
/-- The cotangent map of a local isometry takes unit covectors to unit covectors. -/
theorem unitMap_mem {f : M → M'} (hf : IsLocalRiemannianIsometry (𝓡 (d + 1)) (𝓡 (d + 1)) f)
    (v : UnitBundle d M) :
    IsLocalDiffeomorph.cotangent (hf.isLocalDiffeomorph (n := ∞) (by simp) le_rfl) v.val ∈
      CotangentBundle.cosphereBundle (𝓡 (d + 1)) M' :=
  (norm_snd_cotangent hf v.val).trans v.2

/-- The map of unit bundles `(x, p) ↦ (f x, p ∘ (df_x)⁻¹)` of a local isometry `f`. -/
def unitMap {f : M → M'} (hf : IsLocalRiemannianIsometry (𝓡 (d + 1)) (𝓡 (d + 1)) f)
    (v : UnitBundle d M) : UnitBundle d M' :=
  ⟨IsLocalDiffeomorph.cotangent (hf.isLocalDiffeomorph (n := ∞) (by simp) le_rfl) v.val,
    unitMap_mem hf v⟩

end UnitMap

section Cover

variable {d : ℕ} {N : ClosedManifold.{u} d} {x₀ : N}

/-- The universal cover is a manifold of class `C^1`. -/
instance UniversalCover.instIsManifoldOne : IsManifold (𝓡 (d + 1)) 1 (UniversalCover x₀) :=
  IsManifold.of_le (n := ∞) (by simp)

/-- The metric of the universal cover is of class `C^∞`. -/
instance UniversalCover.instMetricSmooth : IsContMDiffRiemannianBundle (𝓡 (d + 1)) ∞ (Model (d + 1))
    (fun x : UniversalCover x₀ => TangentSpace (𝓡 (d + 1)) x) :=
  UniversalCover.instIsContMDiffRiemannianBundle x₀

/-- The metric of the universal cover is of class `C^1`. -/
instance UniversalCover.instMetricOne : IsContMDiffRiemannianBundle (𝓡 (d + 1)) 1 (Model (d + 1))
    (fun x : UniversalCover x₀ => TangentSpace (𝓡 (d + 1)) x) :=
  UniversalCover.instIsContMDiffRiemannianBundle x₀

/-- The metric of the universal cover is of class `C^2`. -/
instance UniversalCover.instMetricTwo : IsContMDiffRiemannianBundle (𝓡 (d + 1)) 2 (Model (d + 1))
    (fun x : UniversalCover x₀ => TangentSpace (𝓡 (d + 1)) x) :=
  UniversalCover.instIsContMDiffRiemannianBundle x₀

/-- The deck transformations are isometries. -/
theorem isLocalRiemannianIsometry_smul (γ : FundamentalGroup N x₀) :
    IsLocalRiemannianIsometry (𝓡 (d + 1)) (𝓡 (d + 1)) (fun z : UniversalCover x₀ => γ • z) := by
  have hp := UniversalCover.isLocalRiemannianIsometry_proj (I := 𝓡 (d + 1)) x₀
  have hs : ContMDiff (𝓡 (d + 1)) (𝓡 (d + 1)) ∞ (fun z : UniversalCover x₀ => γ • z) :=
    UniversalCover.contMDiff_iff.2 ⟨continuous_const_smul γ, hp.contMDiff⟩
  have hc : (UniversalCover.proj : UniversalCover x₀ → N) ∘ (fun z : UniversalCover x₀ => γ • z) =
      UniversalCover.proj := funext (UniversalCover.proj_smul γ)
  exact IsLocalRiemannianIsometry.of_comp_left (by rw [hc]; exact hp) hp hs

variable (N x₀) in
/-- The projection from the unit bundle of the universal cover to the unit bundle of `N`. -/
def unitProj : UnitBundle d (UniversalCover x₀) → UnitBundle d N :=
  unitMap (UniversalCover.isLocalRiemannianIsometry_proj x₀)

/-- The action of a deck transformation on the unit bundle of the universal cover. -/
def unitDeck (γ : FundamentalGroup N x₀) :
    UnitBundle d (UniversalCover x₀) → UnitBundle d (UniversalCover x₀) :=
  unitMap (isLocalRiemannianIsometry_smul γ)

/-- A geodesic `c : ℝ → N` with unit speed. -/
def IsUnitSpeedGeodesic (c : ℝ → N) : Prop :=
  TauCeti.Manifold.IsGeodesicCurve (𝓡 (d + 1)) c ∧
    ∀ t, ‖(mfderiv 𝓘(ℝ, ℝ) (𝓡 (d + 1)) c t (1 : ℝ) : TangentSpace (𝓡 (d + 1)) (c t))‖ = 1

/-- `L` is the length of a closed geodesic in the free homotopy class of `γ ∈ π₁(N, x₀)`: there is a
geodesic `c` with unit speed and period `L > 0`, and a path `δ` from `x₀` to `c 0` such that `γ` is
the class of `δ`, followed by `c` on `[0, L]`, followed by `δ` backwards. Iterates are counted: `L`
is any period and need not be the least one. -/
def HasGeodesicLength (N : ClosedManifold.{u} d) (x₀ : N) (γ : FundamentalGroup N x₀) (L : ℝ) :
    Prop :=
  0 < L ∧ ∃ c : ℝ → N, IsUnitSpeedGeodesic c ∧ Function.Periodic c L ∧
    ∃ (y : N) (p : Path y y) (δ : Path x₀ y), (∀ t : unitInterval, p t = c (L * t)) ∧
      γ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((δ.trans p).trans δ.symm))

variable (N x₀) in
/-- The space of oriented geodesics of the universal cover: a smooth manifold of dimension `2d` with
a surjective submersion `q` from the unit bundle whose fibres are the orbits of the geodesic flow.
This determines the smooth structure. The reduced form is the two-form that `q` pulls back to the
exterior derivative of the canonical form. -/
structure GeodesicSpace where
  /-- The set of oriented geodesics. -/
  carrier : Type u
  [topology : TopologicalSpace carrier]
  [charted : ChartedSpace (Model (2 * d)) carrier]
  [smooth : IsManifold (𝓡 (2 * d)) ∞ carrier]
  /-- The quotient map from the unit bundle. -/
  q : UnitBundle d (UniversalCover x₀) → carrier
  surjective : Function.Surjective q
  contMDiff_q : ContMDiff (𝓡 (2 * d + 1)) (𝓡 (2 * d)) ∞ q
  submersion : ∀ v, Function.Surjective (mfderiv (𝓡 (2 * d + 1)) (𝓡 (2 * d)) q v)
  fibre : ∀ v w, q v = q w ↔ ∃ t, geodesicFlow d (UniversalCover x₀) t v = w
  /-- The reduced form. The next field says that it is the reduction of `dα`. -/
  form : SmoothForm (𝓡 (2 * d)) carrier ℝ 2
  pullback_form : SmoothForm.mpullback q contMDiff_q form =
    mextDerivₗ (𝓡 (2 * d + 1)) 1 (canonicalForm d (UniversalCover x₀))

namespace GeodesicSpace

attribute [instance] topology charted smooth

/-- A space of geodesics is used as a type. -/
instance instCoeSort : CoeSort (GeodesicSpace N x₀) (Type u) := ⟨carrier⟩

/-- The space of geodesics is a Lindelöf space. -/
instance instLindelofSpace (G : GeodesicSpace N x₀) : LindelofSpace G := by
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (Model (d + 1)) N
  have : SecondCountableTopology (CotangentBundle (𝓡 (d + 1)) (UniversalCover x₀)) :=
    TauCeti.FiberBundle.secondCountableTopology_totalSpace
  have : SecondCountableTopology (UnitBundle d (UniversalCover x₀)) :=
    show SecondCountableTopology
      (Subtype (· ∈ CotangentBundle.cosphereBundle (𝓡 (d + 1)) (UniversalCover x₀))) from
      inferInstance
  exact LindelofSpace.of_continuous_surjective G.contMDiff_q.continuous G.surjective

/-- The model space `ℝ²ᵈ` has dimension `2d`. -/
instance instFactFinrank : Fact (finrank ℝ (Model (2 * d)) = 2 * d) := ⟨by simp⟩

/-- The Liouville current: the measure `|ωᵈ| / d!` of the reduced form `ω` on the space of oriented
geodesics. -/
def current (G : GeodesicSpace N x₀) :
    @Measure G (borel G) :=
  letI : MeasurableSpace G := borel G
  haveI : BorelSpace G := ⟨rfl⟩
  SmoothTwoForm.liouvilleMeasure d G.form

end GeodesicSpace

/-- The oriented geodesic through `v'` has the end points that `Ψ` assigns to the oriented geodesic
through `v`. This is said with orbits of the two fundamental groups. For all points `z` and `z'` of
the universal covers and each `R` there is a `C` such that, for every `γ`: if `γ • z` is at distance
at most `R` from a point on the forward ray of `v`, then `Ψ γ • z'` is at distance at most `C` from
a point on the forward ray of `v'`, and the same for the backward rays. -/
def HasImageEndpoints {N' : ClosedManifold.{u} d} {x₀' : N'}
    (Ψ : FundamentalGroup N x₀ ≃* FundamentalGroup N' x₀') (v : UnitBundle d (UniversalCover x₀))
    (v' : UnitBundle d (UniversalCover x₀')) : Prop :=
  ∀ (z : UniversalCover x₀) (z' : UniversalCover x₀') (R : NNReal), ∃ C : NNReal, ∀ γ,
    (∀ t, 0 ≤ t →
      Manifold.riemannianEDist (𝓡 (d + 1)) (γ • z) (geodesicFlow d _ t v).foot ≤ R →
      ∃ s, 0 ≤ s ∧
        Manifold.riemannianEDist (𝓡 (d + 1)) (Ψ γ • z') (geodesicFlow d _ s v').foot ≤ C) ∧
    ∀ t, t ≤ 0 →
      Manifold.riemannianEDist (𝓡 (d + 1)) (γ • z) (geodesicFlow d _ t v).foot ≤ R →
      ∃ s, s ≤ 0 ∧
        Manifold.riemannianEDist (𝓡 (d + 1)) (Ψ γ • z') (geodesicFlow d _ s v').foot ≤ C

end Cover

end ClosedManifolds

/-! ### Published theorems for Corollary 6.1 -/

noncomputable section PublishedGeodesicTheorems

open scoped Manifold ContDiff Topology TauCeti
open TauCeti Bundle Set

/-- For `r > 0`: a map into a normed space is locally Hölder continuous with exponent `r` in the
charts. -/
def IsHolderWith {n : ℕ} {M F : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
    [NormedAddCommGroup F] (r : ℝ) (f : M → F) (x : M) : Prop :=
  ∃ C : ℝ, ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
    ‖f y - f z‖ ≤ C * ‖extChartAt (𝓡 n) x y - extChartAt (𝓡 n) x z‖ ^ r

/-- **Geodesic flows in negative curvature are Anosov** (Anosov, *Geodesic flows on closed
Riemannian manifolds with negative curvature*, Proc. Steklov Inst. Math. 90 (1967); Fisher and
Hasselblatt, *Hyperbolic flows*, Theorem 5.2.4): the geodesic flow of a closed connected Riemannian
manifold of dimension at least two with negative sectional curvature is Anosov. -/
def AnosovGeodesicFlow : Prop :=
  ∀ (d : ℕ) (N : ClosedManifold.{u} d), 1 ≤ d → N.NegativelyCurved →
    IsAnosov (canonicalForm d N).reebVectorField
      (reebFlow (canonicalForm d N) (isContactForm_canonicalForm d N))

/-- **Marked orbit equivalence** (Butt, *Geom. Topol.* 29 (2025), Construction 2.1, Theorem 2.38 and
Section 2.3.2, after Gromov, *Enseign. Math.* 46 (2000), 391-402, and Hamenstädt, *Ergodic Theory
Dynam. Systems* 12 (1992), 67-74). Let two closed connected Riemannian manifolds of the same
dimension, at least two, have negative sectional curvature. An isomorphism of their fundamental
groups is realized by an equivariant homeomorphism of the unit bundles of the universal covers that
takes the orbits of one geodesic flow to the orbits of the other, preserves their direction and is
locally Hölder continuous. Along each orbit the change of time is some increasing bijection of the
line. -/
def MarkedOrbitEquivalence : Prop :=
  ∀ (d : ℕ) (N N' : ClosedManifold.{u} d), 1 ≤ d → N.NegativelyCurved → N'.NegativelyCurved →
    ∀ (x₀ : N) (x₀' : N') (Ψ : FundamentalGroup N x₀ ≃* FundamentalGroup N' x₀'),
    ∃ F : UnitBundle d (UniversalCover x₀) ≃ₜ UnitBundle d (UniversalCover x₀'),
      (∀ γ v, F (unitDeck γ v) = unitDeck (Ψ γ) (F v)) ∧
      (∀ v, ∃ τ : ℝ ≃o ℝ, ∀ t, F (geodesicFlow d _ t v) = geodesicFlow d _ (τ t) (F v)) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ v, IsHolderWith (n := 2 * d + 1) r
        (fun w => extChartAt (𝓡 (2 * d + 1)) (F v) (F w)) v

/-- **Transitivity** (Fisher and Hasselblatt, *Hyperbolic flows*, Theorem 6.2.11): a smooth Anosov
flow on a closed connected manifold whose periodic points are dense has a dense orbit. -/
def AnosovTransitivity : Prop :=
  ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
    [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M] (X : (x : M) → TangentSpace (𝓡 n) x)
    (φ : Flow ℝ M), IsSmoothFlow X φ → IsAnosov X φ →
    Dense {x | ∃ T, 0 < T ∧ φ T x = x} → ∃ x, Dense (range fun t => φ t x)

/-- **Livšic's theorem** (Fisher and Hasselblatt, *Hyperbolic flows*, Theorem 7.2.1). Let a smooth
Anosov flow on a closed connected manifold have a dense orbit, and let `f` be a real Hölder
continuous function whose integral over every periodic orbit is zero. Then there is a continuous
function `u` such that the integral of `f` along each orbit segment is the difference of the values
of `u` at its end points. -/
def LivsicTheorem : Prop :=
  ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
    [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M] (X : (x : M) → TangentSpace (𝓡 n) x)
    (φ : Flow ℝ M), IsSmoothFlow X φ → IsAnosov X φ → (∃ x, Dense (range fun t => φ t x)) →
    ∀ (f : M → ℝ) (r : ℝ), 0 < r → (∀ x, IsHolderWith (n := n) r f x) →
      (∀ x T, 0 < T → φ T x = x → ∫ t in (0 : ℝ)..T, f (φ t x) = 0) →
      ∃ u : M → ℝ, Continuous u ∧ ∀ x t, ∫ s in (0 : ℝ)..t, f (φ s x) = u (φ t x) - u x

end PublishedGeodesicTheorems

/-! ### Corollary 6.1 -/

noncomputable section MarkedLengths

open scoped Manifold ContDiff Topology TauCeti
open TauCeti Bundle Set MeasureTheory

/-- The conclusion of Corollary 6.1. Each clause is explained where the corollary is proved. -/
structure MarkedRigidity {d : ℕ} (N N' : ClosedManifold.{u} d) (x₀ : N) (x₀' : N')
    (Ψ : FundamentalGroup N x₀ ≃* FundamentalGroup N' x₀') : Prop where
  /-- The geodesic flows have a smooth conjugacy `h` with the same time that pulls the canonical
  contact form back to the canonical contact form. It has a lift `H` to the unit bundles of the
  universal covers that is equivariant for `Ψ`. The map that `H` induces on the oriented geodesics
  is the map on pairs of end points given by `Ψ`. It is a smooth diffeomorphism that preserves the
  reduced form and the Liouville current. -/
  conjugacy : ∃ (h : UnitBundle d N ≃ₘ^∞⟮𝓡 (2 * d + 1), 𝓡 (2 * d + 1)⟯ UnitBundle d N')
    (H : UnitBundle d (UniversalCover x₀) ≃ₘ^∞⟮𝓡 (2 * d + 1), 𝓡 (2 * d + 1)⟯
      UnitBundle d (UniversalCover x₀')),
    (∀ t v, h (geodesicFlow d N t v) = geodesicFlow d N' t (h v)) ∧
    SmoothForm.mpullback h h.contMDiff (canonicalForm d N') = canonicalForm d N ∧
    (∀ v, unitProj N' x₀' (H v) = h (unitProj N x₀ v)) ∧
    (∀ γ v, H (unitDeck γ v) = unitDeck (Ψ γ) (H v)) ∧
    ∀ (G : GeodesicSpace N x₀) (G' : GeodesicSpace N' x₀'),
      ∃ k : G ≃ₘ^∞⟮𝓡 (2 * d), 𝓡 (2 * d)⟯ G',
        (∀ v, k (G.q v) = G'.q (H v)) ∧
        (∀ v v', k (G.q v) = G'.q v' → HasImageEndpoints Ψ v v') ∧
        SmoothForm.mpullback k k.contMDiff G'.form = G.form ∧
        @Measure.map G G' (borel G) (borel G') k G.current = G'.current
  /-- The spaces of oriented geodesics exist: the geodesic flow of the universal cover has a smooth
  quotient, and the exterior derivative of the canonical form descends to a two-form. -/
  geodesicSpace : Nonempty (GeodesicSpace N x₀) ∧ Nonempty (GeodesicSpace N' x₀')
  /-- The two manifolds have the same Riemannian volume. -/
  volume_eq : N.volume = N'.volume

/-- The hypothesis of Corollary 6.1: closed geodesics in free homotopy classes that correspond under
`Ψ` have the same length, for each nontrivial class. Iterates are counted. -/
def EqualMarkedLengths {d : ℕ} (N N' : ClosedManifold.{u} d) (x₀ : N) (x₀' : N')
    (Ψ : FundamentalGroup N x₀ ≃* FundamentalGroup N' x₀') : Prop :=
  ∀ γ, γ ≠ 1 → ∀ L L', HasGeodesicLength N x₀ γ L → HasGeodesicLength N' x₀' (Ψ γ) L' → L' = L

end MarkedLengths

/-! ### The main theorems -/

section TheoremOne

open scoped Manifold ContDiff Topology
open TauCeti Metric Set Filter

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
  sorry

end TheoremOne

section CorollarySix

open scoped Manifold ContDiff Topology TauCeti
open TauCeti Bundle Set MeasureTheory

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
  sorry

end CorollarySix

end ContactRigidity
