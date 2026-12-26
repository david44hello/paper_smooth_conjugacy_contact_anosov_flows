# What to read

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

This folder proves in Lean 4.37.0 the two main results of *Every Time-Preserving Conjugacy Between Smooth Contact Anosov Flows Is Smooth* by Dave Goel, version 1 (`smooth_conjugacy_contact_anosov_flows_v1.tex`, sha256 `8e21e0c35741318b8cedeae3d98bd966c9472e9cc85dbbaa951e039a7b56358d`):

- **Theorem 1.1:** `ContactRigidity.smooth_rigidity` in [ContactRigidity/Main.lean](ContactRigidity/Main.lean).
- **Corollary 6.1:** `ContactRigidity.marked_length_rigidity` in [ContactRigidity/Corollary.lean](ContactRigidity/Corollary.lean).

Both depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Published theorems of other authors are hypotheses of the two theorems.

## Start here

[RegistryChallenge.lean](RegistryChallenge.lean) has the two statements and every definition behind them in one file. It imports only Tau Ceti and Mathlib. The same definitions stand in [ContactRigidity/Defs/Basic.lean](ContactRigidity/Defs/Basic.lean), which the library uses. The objects are the following.

1. **Manifolds and forms.** `Model n` is the Euclidean space `ℝⁿ`. Smooth means `C^∞`. Differential forms, contact forms and the Reeb field are those of Tau Ceti. `reebFlow` is the Reeb flow of a contact form on a closed manifold, defined for all times.
2. **Anosov flows.** `HyperbolicSplitting` consists of a continuous Riemannian metric, a generator without zeros, continuous invariant projections onto a stable and an unstable bundle that together with the line of the generator split the tangent space, and uniform exponential contraction in positive and in negative time. `IsAnosov` says that such a splitting exists. Nothing is said about pinching or about the regularity of the splitting beyond continuity.
3. **Geodesic flow.** The metric identifies unit tangent vectors with unit covectors. `UnitBundle d N` is the bundle of unit covectors with the canonical contact form `p dq`. Its Reeb flow is the geodesic flow with unit speed. The paper uses unit tangent vectors.
4. **Closed manifolds.** `ClosedManifold d` is a closed connected smooth Riemannian manifold of dimension `d + 1`. `NegativelyCurved` says that every sectional curvature of the Levi-Civita connection is negative. The universal cover carries the lifted metric and the action of the fundamental group by isometries.
5. **Marked lengths.** `HasGeodesicLength N x₀ γ L` says that a geodesic with unit speed and period `L > 0` lies in the free homotopy class of `γ`. The number `L` is any period and need not be the least one, so iterates are counted. `EqualMarkedLengths` is the hypothesis of the corollary.
6. **Oriented geodesics.** `GeodesicSpace N x₀` is a smooth manifold of dimension `2d` with a surjective submersion from the unit bundle of the universal cover whose fibres are the orbits of the geodesic flow, together with the reduced form, whose pullback is the exterior derivative of the canonical form. That this form is closed and nondegenerate follows from the pullback and is not stated separately. The corollary proves that such a space exists. Its smooth structure is determined by the submersion, and the corollary holds for each choice. `GeodesicSpace.current` is the Liouville current: the measure `|ωᵈ| / d!` of the reduced form `ω`.
7. **The map on end points.** Lean does not construct the boundary at infinity. `HasImageEndpoints Ψ v v'` expresses the map on end points with orbits of the fundamental groups. If the points `γ • z` stay at bounded distance from the forward ray of `v`, then the points `Ψ γ • z'` stay at bounded distance from the forward ray of `v'`, and the same holds for the backward rays. Since `N` is compact, there are orbit points near the ray arbitrarily far out. In negative curvature such orbit points converge to the end point of the ray as they leave every bounded set, and their images under `Ψ` leave every bounded set as well. So the condition says that the end points of the geodesic of `v'` are the images under `Ψ` of the end points of the geodesic of `v`. This interpretation is standard geometry and is not a theorem in the library.

## The published theorems

The eight hypotheses are the definitions `StableManifoldTheorem`, `ClosingLemma`, `SymplecticFiniteJetTheorem`, `JourneTheorem`, `AnosovGeodesicFlow`, `MarkedOrbitEquivalence`, `AnosovTransitivity` and `LivsicTheorem`. Each comment names the source. The first four are used for Theorem 1.1, and the paper cites these four. It also recalls arguments for three of the eight: for the finite-jet theorem (in the proof of Lemma 2.1), for the continuous dependence of the plaques in each finite order (Section 5.1), and for the equivariant marked orbit equivalence (in the proof of Corollary 6.1). Lean takes these three from the literature.

The normal form of the return map, Lemma 2.1, is a step of the paper. Lean proves a version with a balanced generating function from the finite-jet theorem (`ContactRigidity.exists_normal_form`).

## How the proof goes

1. **Near a periodic point.** The flow is a translation in a strict Darboux chart, and the return map is a hyperbolic symplectic germ. It is brought to a balanced normal form of prescribed finite regularity (`exists_normal_form`, Lemma 2.1). Stable and unstable plaques centred near zero on the opposite axis have gradient graphs of order m when the coordinate regularity is at least m + 2.
2. **Times and stationary values.** The time from an unstable plaque to a stable plaque along a long orbit has an expansion in exponentials with polynomial coefficients. For sufficiently high jets, suppose that for each positive endpoint tolerance, all sufficiently large iterates admit a common linking time in the prescribed small ball. Then the stationary values agree through the prescribed weight (`sameStat_of_linked`, Lemma 3.1).
3. **Algebra.** The coefficient of the stationary value at one weight is computed in `coeff_critValue_eq` (Lemma 4.2). Balanced changes of coordinates preserve stationary values when each nonzero monomial of the generating function has degree at least two in the first group (`exists_balanced_change_linPart`, Lemma 4.4). With the potentials normalized to vanish at zero, the cutoff covering both sets of variable weights and all four families of linear coefficients filling neighbourhoods of zero, induction gives the polynomial axis map (`exists_polynomial_axis_map`). This yields each finite order of smoothness at the centre of a periodic stable plaque (`contMDiffAt_plaque_of_periodic`, part of Proposition 4.1).
4. **Uniform bounds.** For k ≥ 1 with Lam < k·lam and sufficiently large time, the normalized finite cycles have a uniform order-k derivative bound given the initial finite bounds and the contraction, growth and composition estimates. The proof applies `exists_time_uniform_bound` in Section 5.2 to obtain bounds independent of the periodic point. Periodic points are dense, so the bounds hold on all plaques. Journé's lemma uses these uniform bounds and gives smoothness, and the contact form is recovered from the flow and the splitting (`form_eq_of_contMDiff`).
5. **Marked lengths.** The orbit equivalence changes time by a cocycle, the excess time. It vanishes at the periods of closed orbits, because the marked lengths agree. By Livšic's theorem it is a coboundary, and moving along the orbits gives an equivariant conjugacy with the same time (`exists_lift_conjugacy`). Theorem 1.1 makes it smooth. It induces the map on oriented geodesics (`GeodesicSpace.exists_induced_diffeomorph`), and the volumes agree (`volume_eq_of_mpullback`).

## Where Lean takes another route

- **Normal form.** The paper writes the return map as a linear map followed by the flow of a Hamiltonian. Lean uses a generating function whose monomials have equal weight in both groups of variables. The exact complex resonance condition of Lemma 2.1 is outside Lean. The changes of coordinates in Section 4 are given by generating functions as well.
- **Lemma 3.1.** The paper solves a boundary value problem on a long interval and evaluates the coefficient polynomials at zero. Lean follows the potentials of the plaques along the orbit. In balanced coordinates their coefficients are exponential polynomials with unit frequencies, and the value at the start is the stationary value.
- **Uniform bounds.** The paper argues by contradiction along a sequence of orbits. Lean gets the bound directly from one inequality, with a time between a fixed number and its double that is commensurable with the period.
- **Regularity along plaques.** The uniform derivative estimates use ambient target charts. The local proof at a periodic point also uses target plaque parametrizations.
- **End points.** The paper uses an equivariant map between the universal covers and the boundary at infinity. Lean describes the map on pairs of end points by bounded distance of orbit points, as explained above.
- **Volume.** The paper integrates the contact volume over the unit tangent bundle. Lean extends the contact diffeomorphism to the nonzero covectors as a symplectic diffeomorphism and compares the Liouville measures of the punctured unit disc bundles.

## Not in Lean

- The remarks after Theorem 1.1 on return maps at periodic orbits and on the contact volume, which follow from it.
- Lemmas 2.1 and 4.4 with Hamiltonian flows, and Proposition 4.1 for whole leaves. The library has the forms described above.
- Remark 4.3, the example at weight four.
- The remark on unoriented geodesics in the proof of Corollary 6.1, and the alternative way to the Hölder property of the orbit equivalence.
- The discussion of earlier results.

## Modules

- [ContactRigidity/Main.lean](ContactRigidity/Main.lean): Theorem 1.1. The corollary applies it to the unit bundles of negatively curved manifolds, which are its main examples.
- [ContactRigidity/Corollary.lean](ContactRigidity/Corollary.lean): Corollary 6.1.

Definitions:

- [ContactRigidity/Defs/Anosov.lean](ContactRigidity/Defs/Anosov.lean): the Reeb flow is smooth.
- [ContactRigidity/Defs/Basic.lean](ContactRigidity/Defs/Basic.lean): definitions for the two main theorems.
- [ContactRigidity/Defs/Plaques.lean](ContactRigidity/Defs/Plaques.lean): plaques of the strong stable foliation.
- [ContactRigidity/Defs/System.lean](ContactRigidity/Defs/System.lean): contact Anosov flows, time reversal and the invariant splitting.

Algebra of stationary values:

- [ContactRigidity/Algebra/AxisCompare.lean](ContactRigidity/Algebra/AxisCompare.lean): the equation at one weight.
- [ContactRigidity/Algebra/AxisInduction.lean](ContactRigidity/Algebra/AxisInduction.lean): the induction over the weights.
- [ContactRigidity/Algebra/AxisLinear.lean](ContactRigidity/Algebra/AxisLinear.lean): the linear change at one weight.
- [ContactRigidity/Algebra/AxisMap.lean](ContactRigidity/Algebra/AxisMap.lean): families of vectors that fill a neighbourhood of zero.
- [ContactRigidity/Algebra/AxisMatch.lean](ContactRigidity/Algebra/AxisMatch.lean): two families of potentials that agree below one weight.
- [ContactRigidity/Algebra/AxisShear.lean](ContactRigidity/Algebra/AxisShear.lean): the nonlinear changes at one weight.
- [ContactRigidity/Algebra/AxisStep.lean](ContactRigidity/Algebra/AxisStep.lean): the step at one weight.
- [ContactRigidity/Algebra/AxisSubst.lean](ContactRigidity/Algebra/AxisSubst.lean): partial evaluation of polynomials in two copies of the variables.
- [ContactRigidity/Algebra/AxisWeight.lean](ContactRigidity/Algebra/AxisWeight.lean): monomial weights, cuts of a polynomial and reindexing.
- [ContactRigidity/Algebra/Balanced.lean](ContactRigidity/Algebra/Balanced.lean): monomial weights, balanced polynomials and partial evaluations.
- [ContactRigidity/Algebra/BalancedLin.lean](ContactRigidity/Algebra/BalancedLin.lean): balanced changes of coordinates and preservation of stationary values.
- [ContactRigidity/Algebra/BalancedLinAux.lean](ContactRigidity/Algebra/BalancedLinAux.lean): substitution in two groups of variables and filtrations by weight.
- [ContactRigidity/Algebra/BalancedLinChange.lean](ContactRigidity/Algebra/BalancedLinChange.lean): balanced changes of coordinates and formulas for their linear coefficients.
- [ContactRigidity/Algebra/Filtration.lean](ContactRigidity/Algebra/Filtration.lean): leading coefficients in the ring of formal times.
- [ContactRigidity/Algebra/OneWeight.lean](ContactRigidity/Algebra/OneWeight.lean): the stationary value at one weight.
- [ContactRigidity/Algebra/Stat.lean](ContactRigidity/Algebra/Stat.lean): stationary values in a ring of formal times.

Bounds and limits:

- [ContactRigidity/Analysis/BddDeriv.lean](ContactRigidity/Analysis/BddDeriv.lean): maps with bounded derivatives.
- [ContactRigidity/Analysis/BddLimit.lean](ContactRigidity/Analysis/BddLimit.lean): limits of maps with bounded derivatives.
- [ContactRigidity/Analysis/UniformBound.lean](ContactRigidity/Analysis/UniformBound.lean): For k ≥ 1 with Lam < k·lam and sufficiently large time, the normalized finite cycles have a uniform order-k derivative bound given the initial finite bounds and the contraction, growth and composition estimates.
- [ContactRigidity/Analysis/UnitSeq.lean](ContactRigidity/Analysis/UnitSeq.lean): exponential polynomials with unit frequencies.

Near a periodic point:

- [ContactRigidity/Local/AsymClose.lean](ContactRigidity/Local/AsymClose.lean): asymptotic orbits and the local gradient graphs under the centre and regularity conditions above.
- [ContactRigidity/Local/BoundaryValue.lean](ContactRigidity/Local/BoundaryValue.lean): a boundary value problem on a long interval.
- [ContactRigidity/Local/Bounds.lean](ContactRigidity/Local/Bounds.lean): estimates for polynomials on balls.
- [ContactRigidity/Local/Chain.lean](ContactRigidity/Local/Chain.lean): potentials along an orbit.
- [ContactRigidity/Local/Cohomological.lean](ContactRigidity/Local/Cohomological.lean): the linearized conjugacy equation on polynomials.
- [ContactRigidity/Local/ContactLift.lean](ContactRigidity/Local/ContactLift.lean): the lift of a symplectic germ to the contact chart.
- [ContactRigidity/Local/Decay.lean](ContactRigidity/Local/Decay.lean): exponential decay along an orbit that stays near the fixed point.
- [ContactRigidity/Local/Expansion.lean](ContactRigidity/Local/Expansion.lean): estimates and evaluation lemmas for the linking-time expansion.
- [ContactRigidity/Local/GeneratingGerm.lean](ContactRigidity/Local/GeneratingGerm.lean): symplectic germs from generating functions.
- [ContactRigidity/Local/GermAsymptotics.lean](ContactRigidity/Local/GermAsymptotics.lean): orders of vanishing of germs and of polynomials.
- [ContactRigidity/Local/Interaction.lean](ContactRigidity/Local/Interaction.lean): the return map after removal of its linear part.
- [ContactRigidity/Local/InvariantAxes.lean](ContactRigidity/Local/InvariantAxes.lean): the stable and the unstable space in a strict Darboux chart.
- [ContactRigidity/Local/JetAction.lean](ContactRigidity/Local/JetAction.lean): the action of a generating function on potentials.
- [ContactRigidity/Local/LiftChart.lean](ContactRigidity/Local/LiftChart.lean): the coordinate change (q, p, z) ↦ (z + G (q, p), g (q, p)).
- [ContactRigidity/Local/LinearPart.lean](ContactRigidity/Local/LinearPart.lean): the linear part of a hyperbolic symplectic germ.
- [ContactRigidity/Local/LinearSplitting.lean](ContactRigidity/Local/LinearSplitting.lean): symplectic coordinates adapted to a hyperbolic splitting.
- [ContactRigidity/Local/Link.lean](ContactRigidity/Local/Link.lean): existence of linking orbits.
- [ContactRigidity/Local/Model.lean](ContactRigidity/Local/Model.lean): the local model of the return map at a periodic point.
- [ContactRigidity/Local/ModelLemmas.lean](ContactRigidity/Local/ModelLemmas.lean): orbits of the local model near the origin.
- [ContactRigidity/Local/NormalCoord.lean](ContactRigidity/Local/NormalCoord.lean): normal coordinates at a periodic point and the plaques in them.
- [ContactRigidity/Local/NormalCoordProof.lean](ContactRigidity/Local/NormalCoordProof.lean): normal coordinates at a periodic point: the proof.
- [ContactRigidity/Local/NormalForm.lean](ContactRigidity/Local/NormalForm.lean): the balanced normal form of a hyperbolic symplectic germ.
- [ContactRigidity/Local/NormalFormDefect.lean](ContactRigidity/Local/NormalFormDefect.lean): the leading part of the defect is a gradient.
- [ContactRigidity/Local/NormalFormProof.lean](ContactRigidity/Local/NormalFormProof.lean): proof of the balanced normal form.
- [ContactRigidity/Local/NormalFormStep.lean](ContactRigidity/Local/NormalFormStep.lean): one step of the normal form.
- [ContactRigidity/Local/Orbit.lean](ContactRigidity/Local/Orbit.lean): the end point of a long orbit.
- [ContactRigidity/Local/PeriodicLeaf.lean](ContactRigidity/Local/PeriodicLeaf.lean): smoothness of every finite order at the centre of the stable plaque of a periodic point.
- [ContactRigidity/Local/RealUnitSeq.lean](ContactRigidity/Local/RealUnitSeq.lean): real exponential polynomials with unit frequencies.
- [ContactRigidity/Local/ReebChart.lean](ContactRigidity/Local/ReebChart.lean): a strict Darboux chart that straightens the Reeb flow.
- [ContactRigidity/Local/ReturnMap.lean](ContactRigidity/Local/ReturnMap.lean): the return map in a strict Darboux chart.
- [ContactRigidity/Local/SameStat.lean](ContactRigidity/Local/SameStat.lean): the linking-time expansion and comparison. For sufficiently high jets, suppose that for each positive endpoint tolerance, all sufficiently large iterates admit a common linking time in the prescribed small ball. Then the stationary values agree through the prescribed weight.
- [ContactRigidity/Local/Taylor.lean](ContactRigidity/Local/Taylor.lean): Taylor polynomials with control of the gradient, and Legendrian graphs.
- [ContactRigidity/Local/TimeEval.lean](ContactRigidity/Local/TimeEval.lean): evaluation of formal times.
- [ContactRigidity/Local/Transfer.lean](ContactRigidity/Local/Transfer.lean): transfer of links through a conjugacy.
- [ContactRigidity/Local/WeightBasis.lean](ContactRigidity/Local/WeightBasis.lean): decomposition by eigenvalue modulus for a real endomorphism whose eigenvalues all have modulus strictly between zero and one.

From periodic points to the manifold:

- [ContactRigidity/Global/BoundedLeaves.lean](ContactRigidity/Global/BoundedLeaves.lean): uniform bounds along the plaques in the chart.
- [ContactRigidity/Global/Compare.lean](ContactRigidity/Global/Compare.lean): lengths and the flow in charts.
- [ContactRigidity/Global/Density.lean](ContactRigidity/Global/Density.lean): periodic points are dense.
- [ContactRigidity/Global/FoliationChart.lean](ContactRigidity/Global/FoliationChart.lean): the two foliations in a chart.
- [ContactRigidity/Global/FormEq.lean](ContactRigidity/Global/FormEq.lean): a smooth conjugacy with the same time preserves the contact form.
- [ContactRigidity/Global/JointSmooth.lean](ContactRigidity/Global/JointSmooth.lean): families of smooth maps with jointly continuous derivatives.
- [ContactRigidity/Global/LeafBound.lean](ContactRigidity/Global/LeafBound.lean): uniform smoothness along all plaques.
- [ContactRigidity/Global/LeafSmooth.lean](ContactRigidity/Global/LeafSmooth.lean): uniform smoothness along the leaves.
- [ContactRigidity/Global/PeriodicBound.lean](ContactRigidity/Global/PeriodicBound.lean): bounds on the plaques of periodic points that do not depend on the point.
- [ContactRigidity/Global/PeriodicSmooth.lean](ContactRigidity/Global/PeriodicSmooth.lean): the conjugacy on the plaque of a periodic point.
- [ContactRigidity/Global/PlaqueMaps.lean](ContactRigidity/Global/PlaqueMaps.lean): the flow between plaques.
- [ContactRigidity/Global/Smoothness.lean](ContactRigidity/Global/Smoothness.lean): smoothness from uniform smoothness along the leaves.
- [ContactRigidity/Global/StepData.lean](ContactRigidity/Global/StepData.lean): one turn of the flow in charts, with uniform constants.
- [ContactRigidity/Global/WeakPlaques.lean](ContactRigidity/Global/WeakPlaques.lean): strong and weak plaques.

Marked lengths:

- [ContactRigidity/Marked/Basic.lean](ContactRigidity/Marked/Basic.lean): the geodesic flow of a closed manifold and of its universal cover.
- [ContactRigidity/Marked/Cocycle.lean](ContactRigidity/Marked/Cocycle.lean): continuous cocycles over a flow.
- [ContactRigidity/Marked/Conjugacy.lean](ContactRigidity/Marked/Conjugacy.lean): the conjugacy with the same time.
- [ContactRigidity/Marked/FreeFlow.lean](ContactRigidity/Marked/FreeFlow.lean): the geodesic flow of the universal cover in negative curvature.
- [ContactRigidity/Marked/HolderTime.lean](ContactRigidity/Marked/HolderTime.lean): Hölder regularity of continuous travel times between Hölder endpoints of a smooth flow with nonzero generator at the arrival point.
- [ContactRigidity/Marked/Induced.lean](ContactRigidity/Marked/Induced.lean): the induced map on oriented geodesics.
- [ContactRigidity/Marked/Length.lean](ContactRigidity/Marked/Length.lean): closed geodesics and deck transformations.
- [ContactRigidity/Marked/Quotient.lean](ContactRigidity/Marked/Quotient.lean): the space of oriented geodesics.
- [ContactRigidity/Marked/Smooth.lean](ContactRigidity/Marked/Smooth.lean): an equivariant conjugacy of the lifted geodesic flows is smooth.
- [ContactRigidity/Marked/VolCotangent.lean](ContactRigidity/Marked/VolCotangent.lean): the Liouville measure of the unit disc bundle.
- [ContactRigidity/Marked/VolLinear.lean](ContactRigidity/Marked/VolLinear.lean): the volume of the unit ball of covectors.
- [ContactRigidity/Marked/VolSymplectization.lean](ContactRigidity/Marked/VolSymplectization.lean): the extension of a contact diffeomorphism to the nonzero covectors.
- [ContactRigidity/Marked/Volume.lean](ContactRigidity/Marked/Volume.lean): equal volumes.

## Checking the statements

`RegistryChallenge.lean` states the two theorems with open proofs. The few lemmas in that file are needed by the definitions and are proved there. `RegistrySolution.lean` imports the library. `comparator.json` tells `lake comparator` to check that the library proves exactly the two stated theorems and uses only Lean's three standard axioms.

- **Lean 4:** builds the library from its sources.
- **Comparator (`lake comparator`):** compares each statement, with everything that it uses, in the two files.
- **nanoda 0.4.32:** an independent program that checks the exported proofs again.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
