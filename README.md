# Laughlin's One-Third Electron Charge and Anyon Braiding Proven Across Closed Surfaces

Lean 4 formalization of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25442593](https://doi.org/10.5281/zenodo.25442593)).

The paper is about electrons in the lowest Landau level on a closed oriented surface of any genus $`g`$, with the first Haldane pseudopotential as interaction and $`k`$ pins where the electron density vanishes. The surface has area $`2\pi`$ and is dilated by a factor $`L`$. At one-third filling, $`L^2 = 3(N + g - 1) + k`$ for $`N > 2g - 1`$ electrons, the ground space has dimension $`3^g`$. The theorems say that for large $`L`$ it is separated by a gap, that measurements in a compact part of a disc cannot distinguish its states up to very small errors, and that the pins carry one third of an electron charge and are anyons.

## What is assumed

Two published results are hypotheses of the theorems on Sections 6 to 10. The gap theorems (Theorems 3.1 and 5.1) have no such hypothesis: the $`L^2`$ estimate for $`\bar\partial`$ on a compact Riemann surface, which they use, is proved in `lean/LaughlinBerry/DbarL2.lean`. Every other step of the proofs is proved here.

1. `KlevtsovZvonkine`: for $`N > 2g - 1`$, the rank, the smoothness and the Chern character of the Laughlin bundle over the torus of fluxes for lines of degree $`3(N + g - 1)`$, and that there are no Laughlin states if the degree is smaller by one and $`N > g`$ (Klevtsov and Zvonkine, [arXiv:2506.20363](https://arxiv.org/abs/2506.20363), Theorems 1 and 2).
2. `TorusUniformization`: a compact Riemann surface of genus one is $`\mathbb{C}`$ modulo a lattice (Forster, *Lectures on Riemann Surfaces*, Theorem 21.10).

A surface is given by its complex structure, a compatible metric and, from Section 6 on, a symplectic basis of closed one-forms, which defines its genus. That every closed oriented surface has these data is standard and not proved here.

## What is compared

`lean/RegistryChallenge.lean` has the definitions and eleven theorems. It imports Mathlib only. The libraries in `lean/` prove the theorems, and `lean/RegistrySolution.lean` collects them.

1. **Gaps** (Theorems 3.1 and 5.1): `magnetic_gap`, `eventual_gap`, `pins_gap`. For magnetic lines and $`L \ge L_0`$, $`H^2 \ge H/25`$ without pins and $`H_D^2 \ge \gamma H_D`$ with $`k`$ pins. Here $`L_0`$ and $`\gamma > 0`$ depend only on a bound for the geometry of the surface and on $`k`$. The bounds are uniform in the number of electrons, in the flat twists and in the places of the pins. If the occupations of $`k`$ separate points take the place of the projection for the pins, the constants also depend on a lower bound $`s > 0`$ for the physical distances of the points. For auxiliary metrics (`eventual_gap`), $`H^2 \ge H/25`$ holds eventually along each sequence of surfaces with one common bound for the geometry, if $`L \to \infty`$ and the curvature divided by the physical area form tends to one uniformly.
2. **The bundle of ground states** (Proposition 6.1): `state_bundle`. Its rank is $`3^g`$, also where pins coincide, and its Chern character is explicit.
3. **Protection and response** (Section 8): `protection`, `response`, `flux_loops`, `flux_irreducible`. Up to errors smaller than every power of $`1/L`$, measurements in a compact part of a disc act as scalars, the Hall response is one third, and two flux loops commute up to the factor $`\exp(\frac{2\pi i}{3}\int b\wedge b')`$. For large $`L`$ the flux loops act irreducibly.
4. **Braiding and charge** (Theorem 9.3 and Corollary 10.1): `braiding`, `circuit`, `charge`. After division by the phases of single pins, a counterclockwise exchange of two pins in a disc without other pins gives $`e^{i\pi/3}`$. Moving one pin from a compact part of the interior of a region to a compact part of its exterior adds one third to the expected number of electrons in the region. The other pins rest in a compact part of the exterior, away from the end point. Both statements hold up to errors smaller than every power of $`1/L`$.

In the theorems of groups 3 and 4 the complex structure of the surface is fixed. The constants are uniform over the metrics of area $`2\pi`$ in its conformal class whose geometry is bounded by a number $`A`$ and that are comparable with a reference metric up to the factor $`A`$. They are also uniform over all magnetic lines, fluxes and places of the pins as stated. The theorems speak about the transport by the projected connection and not about a finite driving time.

Start with the [README of the `lean` folder](lean/README.md). It links to a guide that explains the definitions, the structure of the proofs and where they differ from the paper.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
