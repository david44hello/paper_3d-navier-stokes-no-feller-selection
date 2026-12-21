# Cryptographic Timestamp Proof — paper_3d-navier-stokes-no-feller-selection (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_3d-navier-stokes-no-feller-selection (v1)`
- **Proof Package Generated:** `2026-12-21 12:35:20 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `48b2fdb964044c9fa2d3b2d0d3871755ace1bae5f268434a2c791c18caf1188c`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-21 12:35:14 UTC** (signed by DigiCert, serial `0xD89C6D88836945BAF8707127890EA7C2`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-21 12:35 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `3d_navier_stokes_no_feller_selection_v1.pdf` | 559,744 | `08fd5afb4db013c030ae9a7d1aafde6928e811e888b6381be6747babbcef362d` |
| `3d_navier_stokes_no_feller_selection_v1.tex` | 79,354 | `60588b0f2d80d992f890327840d65173aa50eabb206fd83986781eb86d4968c9` |
| `3d_navier_stokes_no_feller_selection_v1_source.zip` | 28,821 | `98fc0f80af0b93701a62786b331df20782059def62d1deee6597b49b630ba7df` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `48b2fdb964044c9fa2d3b2d0d3871755ace1bae5f268434a2c791c18caf1188c`) at **`2026-12-21 12:35:14 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `3d_navier_stokes_no_feller_selection_v1.pdf.tsr` certifies `3d_navier_stokes_no_feller_selection_v1.pdf` (SHA-256 `08fd5afb4db013c030ae9a7d1aafde6928e811e888b6381be6747babbcef362d`) at **`2026-12-21 12:35:14 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `48b2fdb964044c9fa2d3b2d0d3871755ace1bae5f268434a2c791c18caf1188c`) — **Pending Bitcoin confirmation — submitted 2026-12-21 12:35 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `3d_navier_stokes_no_feller_selection_v1.pdf.ots` certifies `3d_navier_stokes_no_feller_selection_v1.pdf` (SHA-256 `08fd5afb4db013c030ae9a7d1aafde6928e811e888b6381be6747babbcef362d`) — **Pending Bitcoin confirmation — submitted 2026-12-21 12:35 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25487978
- **GitHub:** https://github.com/david44hello/paper_3d-navier-stokes-no-feller-selection/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25487978`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_3d-navier-stokes-no-feller-selection/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_3d-navier-stokes-no-feller-selection`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_3d-navier-stokes-no-feller-selection (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `3d_navier_stokes_no_feller_selection_v1.pdf` and `3d_navier_stokes_no_feller_selection_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
