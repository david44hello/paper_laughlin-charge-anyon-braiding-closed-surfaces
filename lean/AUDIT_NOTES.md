# Notes on scope

## The two outside results

The theorems on Sections 6 to 10 take two published results as hypotheses, and nothing else from outside is assumed. `magnetic_gap`, `eventual_gap` and `pins_gap` have no such hypothesis.

- `KlevtsovZvonkine`: Theorems 1 and 2 of Klevtsov and Zvonkine (arXiv:2506.20363) for the exponent 3, at the filling $p = 0$ and for $p = -1$. It is a hypothesis of the eight theorems on Sections 6 to 10.
- `TorusUniformization`: a compact Riemann surface of genus one is $\mathbb{C}$ modulo a lattice (Forster, *Lectures on Riemann Surfaces*, Theorem 21.10). It is a hypothesis of the seven theorems on Sections 8 to 10. The proofs use it only in genus one.

The two hypotheses are general statements about compact Riemann surfaces, the second one about those of genus one, and not statements about the surface of the theorem.

The $L^2$ estimate for $\bar\partial$ on a compact Riemann surface (`DbarL2Estimate`; Demailly, *Complex Analytic and Differential Geometry*, Chapter VIII, Theorem 4.5 with Remarks 4.6 and 4.8) is not assumed. It is proved in `LaughlinBerry/DbarL2.lean` (`LaughlinBerry.DbarL2.dbarL2Estimate_holds`). Many lemmas inside the library take it as an argument `F2`, and the proofs of the compared theorems supply it.

## Reading the main theorems

- `magnetic_gap`, `eventual_gap` and `pins_gap` hold in every Hilbert space with annihilation operators for $U$ that satisfy the anticommutation relations, not only in the Fock space.
- The theorems on Sections 6 to 10 hold in every Fock representation of the $L^2$ space of the line. `Lift.rep` in `LaughlinBerry/Lift.lean` constructs one.
- `exists_filled` in `LaughlinBerry/Existence.lean` shows that on every reference surface there are magnetic lines for all numbers $N$ and $k$ with $3(N + g - 1) + k > 0$.
- A `RefSurface` contains a symplectic basis of closed one-forms with integral periods. Its genus is defined by this basis. That every compact surface has such a basis is standard, and it is not proved here.
- In `state_bundle` the Chern character is tested on product cycles (`ProductCycle`), and the Chern character of a bundle is defined by the curvature of its projected connection.
- In `braiding` the calibration is a primitive of the normalized trace curvature of one moving pin. The theorem states that it exists, and the result holds for every choice.
- `charge` holds for every measurable set `Z`. The disc of Corollary 10.1 is a special case.

## Conventions

- Inner products are linear in the second argument. The one-particle measure is the physical area divided by $2\pi$.
- The form $\mathrm{d}\bar z$ has length one where the metric is $2|\mathrm{d}z|^2$.
- The curvature is $F(u, v) = P[\partial_u P, \partial_v P]P$, and `chern` is $\frac{i}{2\pi}F$.
- Statements such as "for all sufficiently large $L$" are written with a threshold that exists, for example `∃ L₀`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
