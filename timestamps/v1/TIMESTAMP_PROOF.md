# Cryptographic Timestamp Proof — paper_laughlin-charge-anyon-braiding-closed-surfaces (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_laughlin-charge-anyon-braiding-closed-surfaces (v1)`
- **Proof Package Generated:** `2026-12-20 07:36:44 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `1b69586417fb323b107c3ec5c02cc694e32edbac69b657142da476f4a3f57d91`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-20 07:36:38 UTC** (signed by DigiCert, serial `0x4FC01765114B4B965BF56B89C562EA4D`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-20 07:36 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `laughlin_charge_anyon_braiding_closed_surfaces_v1.pdf` | 537,244 | `3f8013207fa4a96fa68aa14c403ba84c89c2a1f0a26c247a98ff4cf71bc30db2` |
| `laughlin_charge_anyon_braiding_closed_surfaces_v1_source.zip` | 36,533 | `612a6831cff8cfdddfcf205beb991bd61d18699f26ec218ae85fc3771f1ef976` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `1b69586417fb323b107c3ec5c02cc694e32edbac69b657142da476f4a3f57d91`) at **`2026-12-20 07:36:38 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `laughlin_charge_anyon_braiding_closed_surfaces_v1.pdf.tsr` certifies `laughlin_charge_anyon_braiding_closed_surfaces_v1.pdf` (SHA-256 `3f8013207fa4a96fa68aa14c403ba84c89c2a1f0a26c247a98ff4cf71bc30db2`) at **`2026-12-20 07:36:38 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `1b69586417fb323b107c3ec5c02cc694e32edbac69b657142da476f4a3f57d91`) — **Pending Bitcoin confirmation — submitted 2026-12-20 07:36 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `laughlin_charge_anyon_braiding_closed_surfaces_v1.pdf.ots` certifies `laughlin_charge_anyon_braiding_closed_surfaces_v1.pdf` (SHA-256 `3f8013207fa4a96fa68aa14c403ba84c89c2a1f0a26c247a98ff4cf71bc30db2`) — **Pending Bitcoin confirmation — submitted 2026-12-20 07:36 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25442593
- **GitHub:** https://github.com/david44hello/paper_laughlin-charge-anyon-braiding-closed-surfaces/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25442593`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_laughlin-charge-anyon-braiding-closed-surfaces/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_laughlin-charge-anyon-braiding-closed-surfaces`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_laughlin-charge-anyon-braiding-closed-surfaces (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `laughlin_charge_anyon_braiding_closed_surfaces_v1.pdf` and `laughlin_charge_anyon_braiding_closed_surfaces_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
