# Cryptographic Timestamp Proof — paper_ballisticity-finite-range-rwre (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_ballisticity-finite-range-rwre (v2)`
- **Proof Package Generated:** `2026-12-23 02:13:40 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `92e87534a012b6647c102bda0ced56b4098ae9a67636fef6f2d6c97c2c5733c1`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 02:13:34 UTC** (signed by DigiCert, serial `0x37357BB0C56CFD9472D248C73A5BBA2D`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Confirmed in Bitcoin block #981263 at 2026-12-23 02:36:44 UTC** (block hash `000000000000000000020f68411ecfa154186562c617ce69ddf668625cb2da2a`; cryptographically verified merkle root)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `ballisticity_finite_range_rwre_v2_frozen.pdf` | 955,749 | `59d2a9fcf1016497ee8191e6f90569fa4e21655cf0cafd434612275340a466c4` |
| `ballisticity_finite_range_rwre_v2.tex` | 243,537 | `ae3a7310c7df9cc422f139b5fab39beea22cdbad24b3a6c055bb9a63757dc8cd` |
| `ballisticity_finite_range_rwre_v2_source.zip` | 154,992 | `75a3ad9035478289adac690d79b32d0ce9f4241dffc03b84dc57b202587ef0d2` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `92e87534a012b6647c102bda0ced56b4098ae9a67636fef6f2d6c97c2c5733c1`) at **`2026-12-23 02:13:34 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `ballisticity_finite_range_rwre_v2_frozen.pdf.tsr` certifies `ballisticity_finite_range_rwre_v2_frozen.pdf` (SHA-256 `59d2a9fcf1016497ee8191e6f90569fa4e21655cf0cafd434612275340a466c4`) at **`2026-12-23 02:13:34 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `92e87534a012b6647c102bda0ced56b4098ae9a67636fef6f2d6c97c2c5733c1`) — **Confirmed in Bitcoin block #981263 at `2026-12-23 02:36:44 UTC`** (block `000000000000000000020f68411ecfa154186562c617ce69ddf668625cb2da2a`).
- **OpenTimestamps (`.ots`):** `ballisticity_finite_range_rwre_v2_frozen.pdf.ots` certifies `ballisticity_finite_range_rwre_v2_frozen.pdf` (SHA-256 `59d2a9fcf1016497ee8191e6f90569fa4e21655cf0cafd434612275340a466c4`) — **Confirmed in Bitcoin block #981263 at `2026-12-23 02:36:44 UTC`** (block `000000000000000000020f68411ecfa154186562c617ce69ddf668625cb2da2a`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25549159
- **GitHub:** https://github.com/david44hello/paper_ballisticity-finite-range-rwre/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25549159`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_ballisticity-finite-range-rwre/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_ballisticity-finite-range-rwre`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `ballisticity_finite_range_rwre_v2_frozen.pdf` and `ballisticity_finite_range_rwre_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
