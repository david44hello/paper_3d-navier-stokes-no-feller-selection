# Cryptographic Timestamp Proof — paper_3d-navier-stokes-no-feller-selection (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_3d-navier-stokes-no-feller-selection (v2)`
- **Proof Package Generated:** `2026-12-24 02:16:22 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `40f1691b13c0cd51dab5c0a17d886cf5b2b4043cbdcc5cca0b85e27b725f2e3f`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 02:16:16 UTC** (signed by DigiCert, serial `0xF7FA9602BFC261C3A122C647CDA0F02C`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 02:16 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `3d_navier_stokes_no_feller_selection_v2.pdf` | 583,201 | `0e09a12f3511d24d436ae1bf7b71314ddd97ba878ce117ca8d322b2421440af3` |
| `3d_navier_stokes_no_feller_selection_v2.tex` | 81,018 | `ab0e18ebd913f11106af3df364cef3d364982f7df16e0f789b15cb8fa9fea1e5` |
| `3d_navier_stokes_no_feller_selection_v2_source.zip` | 29,321 | `f6035e0e6efd334a0e1f0291037aa1dab0b2c1518ac05f1e1f32db16c05ad109` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `40f1691b13c0cd51dab5c0a17d886cf5b2b4043cbdcc5cca0b85e27b725f2e3f`) at **`2026-12-24 02:16:16 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `3d_navier_stokes_no_feller_selection_v2.pdf.tsr` certifies `3d_navier_stokes_no_feller_selection_v2.pdf` (SHA-256 `0e09a12f3511d24d436ae1bf7b71314ddd97ba878ce117ca8d322b2421440af3`) at **`2026-12-24 02:16:16 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `40f1691b13c0cd51dab5c0a17d886cf5b2b4043cbdcc5cca0b85e27b725f2e3f`) — **Pending Bitcoin confirmation — submitted 2026-12-24 02:16 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `3d_navier_stokes_no_feller_selection_v2.pdf.ots` certifies `3d_navier_stokes_no_feller_selection_v2.pdf` (SHA-256 `0e09a12f3511d24d436ae1bf7b71314ddd97ba878ce117ca8d322b2421440af3`) — **Pending Bitcoin confirmation — submitted 2026-12-24 02:16 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25565879
- **GitHub:** https://github.com/david44hello/paper_3d-navier-stokes-no-feller-selection/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25565879`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_3d-navier-stokes-no-feller-selection/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_3d-navier-stokes-no-feller-selection`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_3d-navier-stokes-no-feller-selection (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `3d_navier_stokes_no_feller_selection_v2.pdf` and `3d_navier_stokes_no_feller_selection_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
