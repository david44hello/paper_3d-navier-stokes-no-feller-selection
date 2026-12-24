# 3D Navier-Stokes Breaks Every Continuous Forecast Below Its Critical Threshold, Even With Noise

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/IPCLX.DNGRS  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25565879  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25487977

## Abstract

We prove that every selection of global suitable Leray-Hopf solution laws for the three-dimensional incompressible Navier-Stokes equations is discontinuous at a prevalent set of initial velocities, on both Euclidean space and the torus. This holds for every globally Lipschitz Hilbert-Schmidt diffusion on the energy space, including zero noise and arbitrary additive trace-class noise, with no other force. At each of these data, two sequences of smooth approximations force incompatible one-time laws at every sufficiently small fixed positive time. At the limiting datum a continuum of global laws are mutually singular on every initial interval. The result holds in each initial Sobolev topology of order zero to strictly below one half. Even with only an expected energy inequality at bounded stopping times, or in Romito's heat-subtracted additive class, every selection is discontinuous on a dense set; the critical endpoint of order one half and uniqueness from smooth initial velocities remain open. The proof deforms the vortex train of Buckmaster, Coiculescu and Li to obtain arbitrarily small positive maximal growth exponents and uses a centered energy estimate to control arbitrary rough exterior data.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_3d-navier-stokes-no-feller-selection/tree/v2/lean (checked with lake comparator using nanoda 0.4.32; Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000022&version=1). 1 of 4 checked statements is proved unconditionally (the existence of global suitable laws for every initial velocity, in Proposition 4.2), and 3 (Theorem 1.1 (i) and (ii) with the absence of a Feller selection, its last assertion for stopped-energy solutions, and its last assertion for Romito's class) are proved from explicit results of Buckmaster, Coiculescu and Li [2] (Sections 3, 5–7 and 18, some of them in a form that follows from the proofs there) and two textbook facts (the Calderón–Zygmund inequality and the recovery of the pressure) passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Lemma 4.1, the pressure and the convergence for all s at once in Proposition 3.1, the joint realization in Proposition 4.2, Proposition 5.1, the inclusion of the supermartingale formulation of Flandoli and Romito [3] in class (b), the remark on zero noise after Theorem 1.1, and the comparison with [8] above order 1/2 are not formalized in Lean as stated. The Lean proof for Romito's class goes through class (b), where the paper argues directly.

## Contents

- `paper/3d_navier_stokes_no_feller_selection_v2.pdf`: the paper (v2, 19 pages).
- `paper/3d_navier_stokes_no_feller_selection_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d-navier-stokes-no-feller-selection/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d-navier-stokes-no-feller-selection/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-21 12:35:14 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981060** (`2026-12-21 12:49:00 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d-navier-stokes-no-feller-selection/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d-navier-stokes-no-feller-selection/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 02:16:16 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981385** (`2026-12-24 03:40:08 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
