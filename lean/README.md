<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-23-000074](https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000074&version=1).**

All main theorems of the paper are proved, given cited theorems from the literature (listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 23, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_laughlin-charge-anyon-braiding-closed-surfaces/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: Laughlin's One-Third Electron Charge and Anyon Braiding Proven Across Closed Surfaces

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_laughlin-charge-anyon-braiding-closed-surfaces).

This folder proves the main results of the paper for electrons in the lowest Landau level on closed surfaces of every genus, with the first Haldane pseudopotential as interaction.

- **Theorems 3.1 and 5.1** (spectral gaps without pins and with any fixed number of pins: for magnetic lines for all large $L$, with constants that depend on the surface only through a bound for its geometry, and without pins also for auxiliary metrics, eventually along each sequence of bounded geometry in which $L \to \infty$ and the curvature ratio tends to one uniformly): proved without an outside result as a hypothesis. The $L^2$ estimate for $\bar\partial$ on a compact Riemann surface, which the proofs use, is proved in `LaughlinBerry/DbarL2.lean`.
- **Proposition 6.1** (at one-third filling and for more than $2g - 1$ electrons, the bundle of ground states over fluxes and pins, of rank $3^g$, and its Chern character): proved from the theorem of Klevtsov and Zvonkine.
- **Propositions 8.1 and 8.2** (measurements in a compact part of a disc act as scalars, the Hall response is one third, two flux loops commute up to a factor $\exp(\frac{2\pi i}{3}\int b\wedge b')$, and the flux loops act irreducibly), **Theorem 9.3** (exchange phases of braids, after calibration with a single pin, and the further factor $\exp(\frac{2\pi i}{3})$ when the closed path of one pin winds once more around a second pin) and **Corollary 10.1** (the charge of one third): proved from the theorem of Klevtsov and Zvonkine and the uniformization of surfaces of genus one. These statements hold at one-third filling for large $L$. All of them except irreducibility have errors smaller than every power of $1/L$.

These two published results are the only outside results that are assumed: `KlevtsovZvonkine` (arXiv:2506.20363) and `TorusUniformization` (Forster). Every theorem has the ones that it uses as hypotheses. The data of a surface include a compatible metric and, from Section 6 on, a symplectic basis of closed one-forms; that every closed surface has them is standard and not proved here. All proofs use only Lean's three standard axioms. The one file with open proofs is `RegistryChallenge.lean`. It states the eleven compared theorems for an independent check with `lake comparator`. Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). The scope of each statement is in `CLAIM_MAP.tsv` and [AUDIT_NOTES.md](AUDIT_NOTES.md).

## How to check it

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
lake comparator --config comparator.json
```

The script scans the sources, builds the libraries, the challenge and the solution, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. The comparator checks that the library proves exactly the statements of the challenge.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
