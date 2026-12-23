# Laughlin's One-Third Electron Charge and Anyon Braiding Proven Across Closed Surfaces

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-23)  
**Permanent record:** https://mathpreprints.org/XCJSM.FKMAO  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25554460  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25442592

## Abstract

We derive the fractional charge and exchange statistics of Laughlin quasiholes from a gapped continuum electron Hamiltonian on closed oriented surfaces of arbitrary fixed genus. We prove, for all sufficiently large linear size L, a uniform spectral gap (at least 1/25 for the unpinned normalized pair interaction) for the full first Haldane pseudopotential in the fermionic lowest Landau level, together with a uniform positive gap for any fixed number of point pins along separated braids. At one-third filling, using the rank and Chern character of the Laughlin bundle from Klevtsov and Zvonkine, the 3^g ground states on a surface of genus g are indistinguishable by bounded measurements in a macroscopic disk, the physical Berry connection gives the one-third Hall response at every flux and the irreducible projective finite Heisenberg algebra of flux insertions, and moving one pin into a disk (with the other pins outside the disk) removes one third of an electron in expectation. After calibration by single-pin motion with the other pins outside the disk, a counterclockwise exchange acts by e^{i*pi/3} (+60 degrees) and a full winding by e^{2*pi*i/3} (+120 degrees). All of these protection, Hall-response, flux-algebra, charge, and braiding statements hold up to errors decaying faster than every inverse power of L for fixed separated configurations and paths. The proof combines a local transfer of a spherical positivity certificate, vector-bundle curvature identities, and a fixed-field comparison of states differing by one electron and three holes, requiring no screening assumption.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_laughlin-charge-anyon-braiding-closed-surfaces/tree/v2/lean (Theorems 3.1, 5.1, and 9.3, Propositions 6.1, 8.1, and 8.2, Corollary 10.1, and the irreducible action of the flux loops in Section 8, stated as eleven theorems and checked with lake comparator using nanoda 0.4.32; Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000074&version=1). They are proved using only Lean's three standard axioms. Theorems 3.1 and 5.1 assume no outside result: the L^2 estimate for ∂̄ that they use (Demailly [4], Chapter VIII, Theorem 4.5) is proved in Lean on compact Riemann surfaces. The other results are proved from two published results that are taken as hypotheses: Theorems 1 and 2 of Klevtsov and Zvonkine [12] for the exponent 3, and, from Section 8 on, the uniformization of surfaces of genus one (Forster, Lectures on Riemann Surfaces, Theorem 21.10). No step of the paper is assumed. The lemmas are steps of the proofs, and Lean proves what it needs of them in versions of its own. In Theorem 3.1 for magnetic lines and in Theorem 5.1 the constants depend on the surface only through a bound for its geometry. In Propositions 8.1 and 8.2, Theorem 9.3, and Corollary 10.1 the constants are uniform over the metrics of one conformal class that have bounded geometry and are comparable with a fixed metric of the class, for example over every compact smooth family. That a compact family of metrics whose complex structure moves has common constants is not formalized. In Proposition 6.1 the Chern character is tested on product cycles, and the descent to the symmetric product is stated for fixed flux. Isothermal coordinates, local holomorphic frames, the Riemann mapping theorem, and the existence of a symplectic basis of closed one-forms are standard and are not proved in Lean.

## Contents

- `paper/laughlin_charge_anyon_braiding_closed_surfaces_v2.pdf`: the paper (v2, 24 pages).
- `paper/laughlin_charge_anyon_braiding_closed_surfaces_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_laughlin-charge-anyon-braiding-closed-surfaces/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 07:36:38 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980901** (`2026-12-20 07:58:04 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_laughlin-charge-anyon-braiding-closed-surfaces/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_laughlin-charge-anyon-braiding-closed-surfaces/blob/main/timestamps/v2/SHA256SUMS.txt) (143 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-23 07:25:26 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981286** (`2026-12-23 07:28:20 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
