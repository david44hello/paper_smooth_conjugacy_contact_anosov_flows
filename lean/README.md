<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Both main results of the paper, Theorem 1.1 and Corollary 6.1, are proved in Lean 4 from Lean's three standard axioms, given eight published theorems of other authors. These theorems are not formalized in Lean. Theorem 1.1 takes four of them as hypotheses, Corollary 6.1 takes all eight. Only these published theorems are assumed. For three of them the paper also recalls an argument, and Lean does not prove these arguments.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | the proofs build under Lean 4.37.0 with no axiom beyond Lean's three and no open proof | passed |
| nanoda | an independent proof checker (`nanoda 0.4.32`), run on the same proofs | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_smooth_conjugacy_contact_anosov_flows/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.
Lean 4 source: https://github.com/david44hello/paper_smooth_conjugacy_contact_anosov_flows/tree/main/lean

# Every Time-Preserving Conjugacy Between Smooth Contact Anosov Flows Is Smooth

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_smooth_conjugacy_contact_anosov_flows). Theorem 1.1 and Corollary 6.1 are proved in Lean given eight published theorems, four of them for Theorem 1.1. These theorems are hypotheses and are not formalized in Lean: the stable manifold theorem for Anosov flows, the Anosov closing lemma, the finite-jet theorem of Banyaga, de la Llave and Wayne, Journé's regularity lemma, the Anosov property of geodesic flows in negative curvature, the marked orbit equivalence, transitivity of Anosov flows with dense periodic points on connected manifolds, and Livšic's theorem.

## What is proved

1. **Theorem 1.1 (`ContactRigidity.smooth_rigidity`).** Let `α` and `α'` be smooth contact forms on closed manifolds of dimension `2d + 1`, `d ≥ 1`, whose Reeb flows are Anosov. If a homeomorphism `h` conjugates the two flows with the same time, then `h` and its inverse are smooth and `h*α' = α`.
2. **Corollary 6.1 (`ContactRigidity.marked_length_rigidity`).** Let `N` and `N'` be closed connected Riemannian manifolds of dimension `d + 1 ≥ 2` with negative sectional curvature, and let `Ψ` be an isomorphism of their fundamental groups. Suppose that closed geodesics in corresponding free homotopy classes have the same length, for every nontrivial class, iterates counted. Then:
   - the geodesic flows with unit speed have a smooth conjugacy with the same time that preserves the canonical contact forms and has a lift to the unit bundles of the universal covers that is equivariant for `Ψ`,
   - the map on oriented geodesics of the universal covers that `Ψ` gives on pairs of end points is a smooth diffeomorphism, preserves the reduced two-forms (whose pullbacks to the unit bundles are the exterior derivatives of the canonical forms), and carries the Liouville current of the first manifold to that of the second,
   - the two manifolds have the same Riemannian volume.

The corollary does not say that the two manifolds are isometric. Lean does not construct the boundary at infinity. It describes the map on pairs of end points by orbit points of the fundamental groups: those within a fixed distance of a ray go to orbit points within a bounded distance of the corresponding ray (`HasImageEndpoints`). That this condition determines the end points is standard geometry and is not proved in Lean, see [WHAT_TO_READ.md](WHAT_TO_READ.md).

## What is assumed

The proofs assume eight published theorems of other authors. Each one is stated in full in [ContactRigidity/Defs/Basic.lean](ContactRigidity/Defs/Basic.lean) and enters the theorems as a hypothesis, never as an axiom.

Hypotheses of Theorem 1.1 and of Corollary 6.1:

| Name in Lean | Theorem | Source |
| --- | --- | --- |
| `StableManifoldTheorem` | stable manifold theorem for smooth Anosov flows on closed manifolds, with smooth plaques whose derivatives of each order depend continuously on the centre, including the local characterization by uniformly close forward orbits that converge to one another | Fisher and Hasselblatt, *Hyperbolic flows*, Theorem 6.1.1; for all derivatives Hirsch and Pugh, *Stable manifolds and hyperbolic sets*, Proc. Sympos. Pure Math. 14 (1970), as stated by Hurder and Katok, *Publ. Math. IHÉS* 72 (1990), page 10 |
| `ClosingLemma` | Anosov closing lemma, for one orbit segment of length at least one | Fisher and Hasselblatt, Theorem 5.3.10 |
| `SymplecticFiniteJetTheorem` | finite jets determine a hyperbolic symplectic germ up to a symplectic conjugacy of finite regularity tangent to the identity | Banyaga, de la Llave and Wayne, *J. Geom. Anal.* 6 (1996) |
| `JourneTheorem` | regularity lemma for continuous functions that are uniformly smooth along two continuous foliations with uniformly smooth leaves and complementary tangent spaces | Journé, *Rev. Mat. Iberoamericana* 4 (1988) |

Further hypotheses of Corollary 6.1:

| Name in Lean | Theorem | Source |
| --- | --- | --- |
| `AnosovGeodesicFlow` | the geodesic flow of a closed connected manifold of dimension at least two with negative curvature is Anosov | Anosov, Proc. Steklov Inst. Math. 90 (1967); Fisher and Hasselblatt, Theorem 5.2.4 |
| `MarkedOrbitEquivalence` | for two closed connected negatively curved manifolds of the same dimension, an isomorphism of fundamental groups is realized by an equivariant, locally Hölder orbit equivalence of the lifted geodesic flows with increasing bijective time changes and a common positive Hölder exponent | Butt, *Geom. Topol.* 29 (2025), Construction 2.1, Theorem 2.38, Section 2.3.2, after Gromov, *Enseign. Math.* 46 (2000), and Hamenstädt, *Ergodic Theory Dynam. Systems* 12 (1992) |
| `AnosovTransitivity` | an Anosov flow on a closed connected manifold with dense periodic points has a dense orbit | Fisher and Hasselblatt, Theorem 6.2.11 |
| `LivsicTheorem` | Livšic's theorem for Hölder functions and smooth Anosov flows with a dense orbit on closed connected manifolds | Fisher and Hasselblatt, Theorem 7.2.1 |

The paper also recalls arguments for three of these: the finite-jet theorem in the proof of Lemma 2.1, the continuous dependence of the plaques in each finite order in Section 5.1, and the equivariant marked orbit equivalence in the proof of Corollary 6.1. Lean takes all three from the literature.

## What is not in Lean

- Remarks that follow from Theorem 1.1 and are not stated separately: the linear return maps at corresponding periodic orbits are symplectically conjugate, and the conjugacy preserves the contact volume.
- The Hamiltonian formulations of Lemmas 2.1 and 4.4 and the exact complex resonance condition in Lemma 2.1. Lean uses balanced generating functions. In Lemma 4.4 every nonzero monomial must have degree at least two in the first group of variables.
- Proposition 4.1 for whole leaves. The library proves smoothness of each finite order at the centre of the stable plaque of a periodic point, and passes from there to all plaques.
- Remark 4.3, an example of an interaction at weight four.
- The remark in the proof of Corollary 6.1 on unoriented geodesics, and the alternative way to the Hölder property of the orbit equivalence.
- The discussion of earlier results.

See [CLAIM_MAP.tsv](CLAIM_MAP.tsv) for the map from the paper to Lean and [WHAT_TO_READ.md](WHAT_TO_READ.md) for the definitions, the proof and the places where Lean takes another route.

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It checks the frozen statement files, scans every Lean source for forbidden constructs (it allows exactly the two open theorem bodies in `RegistryChallenge.lean`), builds the library and checks the axioms of the ten primary declarations in the `lean_declaration` column of the claim map. It prints a summary. The first run also builds the part of Tau Ceti that the proof uses. The final lines are

       Audited 10 distinct declarations across 8 mapped rows (0 unmapped).
       PASS All mapped declarations use only permitted kernel axioms.
       PASS Build, source scan and mapped declaration audit.

3. To see Lean's own axiom reports for the two theorems, run `lake env lean PrintAxioms.lean`. To compare the statements with the proofs, run

       lake comparator --config=comparator.json

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
