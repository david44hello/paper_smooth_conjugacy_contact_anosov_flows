# Every Time-Preserving Conjugacy Between Smooth Contact Anosov Flows Is Smooth

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/JXVKW.SJWNG  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25653706  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25645755

## Abstract

Every time-preserving topological conjugacy of smooth Anosov Reeb flows on closed manifolds is a smooth diffeomorphism preserving the contact forms. No pinching or regularity of the Anosov splitting beyond that supplied by hyperbolicity is required. At each periodic orbit we extract a stationary value from the temporal function of stable and unstable plaques. Successive symplectic changes of coordinates recover the two axis maps even when the return map has resonances or Jordan blocks. Interpolation on plaques centered on a single periodic orbit gives derivative bounds independent of the orbit. As a consequence, the marked length spectrum of a closed negatively curved Riemannian manifold determines its Liouville current and its Riemannian volume.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_smooth_conjugacy_contact_anosov_flows/tree/main/lean ([fixed version](https://github.com/david44hello/paper_smooth_conjugacy_contact_anosov_flows/tree/v1.01/lean)). Lean 4 and `nanoda` 0.4.32 checked the proofs. `lake comparator` compared both main statements. Theorem 1.1 (`ContactRigidity.smooth_rigidity`) shows that a time-preserving topological conjugacy of smooth Anosov Reeb flows on closed contact manifolds of dimension at least three is a smooth diffeomorphism preserving the contact forms. It uses four published results on stable manifolds, Anosov closing, symplectic finite jets and regularity along foliations. Corollary 6.1 (`ContactRigidity.marked_length_rigidity`) uses those four and four more on the Anosov property of geodesic flows, marked orbit equivalence, transitivity and the Livšic equation. For closed connected negatively curved Riemannian manifolds of the same dimension at least two, equal marked lengths give a smooth strict contact conjugacy respecting the marking, preservation of the reduced forms and Liouville currents on oriented geodesic spaces, and equal volumes. Lean describes the correspondence of endpoints by group orbits. The boundary interpretation is outside the formalization. The eight cited results are explicit inputs to the Lean theorems and are not formalized in Lean. Lean adds no axioms to its three standard ones and assumes no computer checks. The paper recalls arguments for three of these inputs, as explained in the [proof guide](lean/WHAT_TO_READ.md). The [Lean README](lean/README.md) lists the secondary statements omitted or proved in a different form.

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_smooth_conjugacy_contact_anosov_flows/

## Contents

- `paper/smooth_conjugacy_contact_anosov_flows_v2.pdf`: the paper (v2, 14 pages).
- `paper/smooth_conjugacy_contact_anosov_flows_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1.01`** — [`timestamps/v1.01/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_smooth_conjugacy_contact_anosov_flows/blob/main/timestamps/v1.01/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1.01/SHA256SUMS.txt`](https://github.com/david44hello/paper_smooth_conjugacy_contact_anosov_flows/blob/main/timestamps/v1.01/SHA256SUMS.txt) (103 files: lean/) | RFC 3161 (DigiCert): `2026-12-26 08:31:04 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-26 08:31 UTC`)
- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_smooth_conjugacy_contact_anosov_flows/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_smooth_conjugacy_contact_anosov_flows/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 03:35:44 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981635** (`2026-12-26 03:55:38 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_smooth_conjugacy_contact_anosov_flows/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_smooth_conjugacy_contact_anosov_flows/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 10:40:52 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981680** (`2026-12-26 11:21:01 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
