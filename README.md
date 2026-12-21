# 3D Navier–Stokes Breaks Every Continuous Forecast Below Its Critical Threshold, Even With Noise

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v1 (`December 21, 2026, 12:33 UTC`)  
**Zenodo DOI (v1):** `https://doi.org/10.5281/zenodo.25487978`  
**Latest version DOI:** `https://doi.org/10.5281/zenodo.25487977`  
**MSC 2020:** 76D05, 60H15, 35Q30, 35R60  

## Abstract

We prove that every selection of global suitable Leray–Hopf solution laws for the three-dimensional incompressible Navier–Stokes equations is discontinuous at a prevalent set of initial velocities, on both Euclidean space and the torus. This holds for every globally Lipschitz Hilbert–Schmidt diffusion on the energy space, including zero noise and arbitrary additive trace-class noise, with no other force. At each of these data, two sequences of smooth approximations force incompatible one-time laws at every sufficiently small fixed positive time. At the limiting datum a continuum of global laws are mutually singular on every initial interval. The result holds in each initial Sobolev topology of order zero to strictly below one half. Even with only an expected energy inequality at bounded stopping times, or in Romito's heat-subtracted additive class, every selection is discontinuous on a dense set; the critical endpoint of order one half and uniqueness from smooth initial velocities remain open. The proof deforms the vortex train of Buckmaster, Coiculescu and Li to obtain arbitrarily small positive maximal growth exponents and uses a centered energy estimate to control arbitrary rough exterior data.

## Contents

- `3d_navier_stokes_no_feller_selection_v1.pdf` — compiled preprint (19 pages).
- `3d_navier_stokes_no_feller_selection_v1.tex` — standalone LaTeX source (`amsart`, builds cleanly with `pdflatex`).
- [`timestamps/`](https://github.com/david44hello/paper_3d-navier-stokes-no-feller-selection/tree/main/timestamps) — cryptographic timestamp proofs (RFC 3161 and OpenTimestamps).

## License

All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-21 12:35:14 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981060** (`2026-12-21 12:49:00 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
