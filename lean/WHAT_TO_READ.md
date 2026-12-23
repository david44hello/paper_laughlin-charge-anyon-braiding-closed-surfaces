# What to read

This guide explains what the Lean files prove about *Laughlin's One-Third Electron Charge and Anyon Braiding Proven Across Closed Surfaces* and where to look. Section, theorem and equation numbers are those of version 1 of the paper ([doi:10.5281/zenodo.25442593](https://doi.org/10.5281/zenodo.25442593)).

## The short version

1. The main results are Theorems 3.1, 5.1 and 9.3, Propositions 6.1, 8.1 and 8.2, and Corollary 10.1. They are eleven theorems in Lean. The three gap theorems are about the Hamiltonian of the paper. The other eight are about its ground space, which is defined by the conditions that the interaction and the pin terms vanish. All hold on closed surfaces of every genus.
2. Two published results are assumed: the theorem of Klevtsov and Zvonkine on the Laughlin bundle, and the uniformization of surfaces of genus one. Each is a hypothesis of the theorems that use it. It is the cited result, written in the terms of this library and only in the case that is needed. The three gap theorems use neither of them.
3. To trust the result you need to read `RegistryChallenge.lean`. It has all definitions, the two hypotheses and the eleven statements in one file, and it imports Mathlib only. Lean checks the rest.

## The compared statements

`RegistryChallenge.lean` repeats the definitions of `LaughlinDefs.lean` that the theorems need, and states the eleven theorems with open proofs. The library proves the same statements under the same names, and `RegistrySolution.lean` collects them.

| Paper | Lean | File | Assumes |
| --- | --- | --- | --- |
| Theorem 3.1, magnetic lines | `LaughlinSurface.magnetic_gap` | `LaughlinSurface/Corollaries` | nothing |
| Theorem 3.1, auxiliary metrics | `LaughlinSurface.eventual_gap` | `LaughlinSurface/Corollaries` | nothing |
| Theorem 5.1 | `LaughlinBerry.pins_gap` | `LaughlinBerry/PinnedGap` | nothing |
| Proposition 6.1 | `LaughlinBerry.state_bundle` | `LaughlinBerry/Main` | (a) |
| Proposition 8.1 | `LaughlinBerry.protection` | `LaughlinBerry/Main` | (a), (b) |
| Proposition 8.2, curvature | `LaughlinBerry.response` | `LaughlinBerry/Main` | (a), (b) |
| Proposition 8.2, flux loops | `LaughlinBerry.flux_loops` | `LaughlinBerry/Main` | (a), (b) |
| Section 8, the flux loops act irreducibly | `LaughlinBerry.flux_irreducible` | `LaughlinBerry/Irreducible` | (a), (b) |
| Theorem 9.3, braids | `LaughlinBerry.braiding` | `LaughlinBerry/Main` | (a), (b) |
| Theorem 9.3, circuit around a second pin | `LaughlinBerry.circuit` | `LaughlinBerry/Main` | (a), (b) |
| Corollary 10.1 | `LaughlinBerry.charge` | `LaughlinBerry/Main` | (a), (b) |

## The two hypotheses

| | Name in Lean | Source | What it says |
| --- | --- | --- | --- |
| (a) | `KlevtsovZvonkine` | S. Klevtsov and D. Zvonkine, [arXiv:2506.20363](https://arxiv.org/abs/2506.20363), Theorems 1 and 2 | For the exponent $b = 3$ and $N > 2g - 1$: at the filling $p = 0$ the Laughlin states form a smooth bundle of rank $3^g$ over the torus of fluxes with Chern character $3^g e^{-\theta/3}$, and for $p = -1$ and $N > g$ there are none |
| (b) | `TorusUniformization` | O. Forster, *Lectures on Riemann Surfaces*, Theorem 21.10 | A compact Riemann surface of genus one is $\mathbb{C}$ modulo a lattice |

In (a) the Chern character is written with the curvature of the projected connection, as integrals over coordinate tori.

The $L^2$ estimate for $\bar\partial$ (J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter VIII, Theorem 4.5 with Remarks 4.6 and 4.8) is not assumed. `LaughlinBerry/DbarL2.lean` proves it for a line $E$ on a compact Riemann surface: if the curvature of $E \otimes K^{-1}$ is at least $c > 0$ times the area form, every smooth $(0,1)$-form $f$ with values in $E$ is $\bar\partial s$ with $\lVert s\rVert^2 \le c^{-1}\lVert f\rVert^2$ (`DbarL2Estimate` in `LaughlinDefs.lean`). The lines of the paper satisfy this condition for large $L$ (`twisted_of_curvIn` in `LaughlinSurface/Decay.lean`). The Poisson equation on a surface, the reciprocity law for the pins and the Chern–Weil argument are proved.

## The definitions

All are in `LaughlinDefs.lean`.

1. **Surfaces.** A surface has a complex structure, and a metric is a positive density in every holomorphic chart (`SurfMetric`). `BoundedGeom A` bounds its geometry by one number `A`. A line is given by holomorphic transition functions (`HolLine`) and a Hermitian metric (`HermWeight`). `CurvIn` compares its curvature with an area form.
2. **The interaction.** `SurfaceModel` contains the spaces $U = H^0(\mathcal{L})$ and $V = H^0(\mathcal{L}^2 \otimes K)$ with the inner products of the paper, the pair map $T$, and any Hilbert space with annihilation operators for $U$. `H` is $\mathsf{L}_2(T^*T)$, `HPin D` is $H + \mathrm{d}\Gamma(\Pi_D)$, and `HOcc` has the occupations of single points instead.
3. **Fluxes.** A flux is a closed real one-form `a` (`closedForms`), and it changes the connection to $\nabla - 2\pi i a$. `SympBasis` is a symplectic basis with integral periods.
4. **Ground spaces.** `MagLine R A` is a magnetic line on the surface `R` dilated by `L`, with its own metric, which has area $2\pi$ before the dilation. The one-particle space is the whole $L^2$ space, so it does not change with the flux. `ground W a D N` is the space of the states of $N$ electrons in the lowest level at the flux `a` that vanish on the pins `D` and on which the interaction vanishes. These are exactly the states of $N$ electrons in the lowest level on which the Hamiltonian with pins, for the line with this flux, vanishes, because the interaction is twice the integral of $B_0(x)^* B_0(x)$ and the pin term is not negative. The library proves this (`Transfer.mem_ground` in `LaughlinBerry/Transfer.lean`), but it is not one of the eleven compared theorems. `Filled N k` is $L^2 = 3(N + g - 1) + k$.
5. **Transport.** `P` is the projection to the ground space, `curvature` is $P[\partial_u P, \partial_v P]P$ and `chern` is $\frac{i}{2\pi}F$. Lean gives a function the derivative zero where it is not differentiable, so `state_bundle` and `response` also state that `P` is smooth. `IsParallel` is parallel transport along a path with finitely many corners, and `Loop` is the transport around a loop of fluxes with the identification of the endpoint. The transport is unique: `loop_unique` in `LaughlinBerry/Protect.lean` for loops, and `IsParallel.sub` with `IsParallel.norm_eq` in `LaughlinBerry/Transport.lean` for paths. It exists: `braiding` states this for each braid and all $L \ge L_0$, where $L_0$ depends on the braid. In general it follows from the smoothness of `P` (`exists_parallel` in `LaughlinBerry/Transport.lean`).
6. **Braids.** `Braid n` has $n$ strands in the unit disc. `HasExponent` is the signed exponent, defined by the winding number of $\prod_{i<j}(x_i - x_j)^2$. `IsCalibration` says that a one-form is a primitive of the normalized trace curvature of a single moving pin, with the other pins fixed.

On every reference surface the setting is not empty. `exists_filled` in `LaughlinBerry/Existence.lean` gives one bound `A` and with it a magnetic line for every filling with $L^2 > 0$, and a Fock representation of its one-particle space.

## What the statements cover, and what they do not

1. **Uniformity in the metric.** In Theorem 3.1 for magnetic lines and in Theorem 5.1 the constants depend on the surface only through a bound for its geometry. For auxiliary metrics the bound of Theorem 3.1 holds eventually along each sequence of surfaces with one common bound for the geometry in which $L \to \infty$ and the curvature divided by the physical area form tends to one uniformly, as in the paper. In Propositions 8.1 and 8.2, Theorem 9.3 and Corollary 10.1 the constants are uniform over the metrics of area $2\pi$ in one conformal class that have bounded geometry and are comparable with a fixed metric of the class, for example over every compact smooth family. That a compact family of metrics whose complex structure moves has common constants is not formalized. In Lean one number `A` bounds the geometry, and in Sections 8 to 10 it also bounds the ratio of the metric to a reference metric from both sides. For a compact smooth family of metrics in one conformal class there is one `A` for both conditions (`exists_boundedGeom_family` in `LaughlinSurface/FamilyGeom.lean`).
2. **The dictionary.** The files start from a complex structure with a compatible metric, and from a holomorphic line with a Hermitian metric. The passage from an oriented Riemannian surface with a unitary connection to these data uses isothermal coordinates and local holomorphic frames. It is standard and not formalized, and neither is the smooth dependence of isothermal coordinates on the metric. The disc in Proposition 8.1 and Theorem 9.3 is in Lean a holomorphic chart onto the open unit disc. That an embedded disc has such a chart is the Riemann mapping theorem, and it is not proved here. The data of a surface from Section 6 on include a symplectic basis of closed one-forms with integral periods, which defines the genus. That every closed surface has one is standard, and it is not proved here. Corollary 10.1 is stated for every measurable set `Z` and needs no chart.
3. **Families of discs.** `protection` holds for every compact subset `K` of one coordinate disc, and the constants $C$ and $L_0$ depend on `K` and on the disc. The paper also speaks about finitely many pairs of discs, and about a compact smooth family of pairs with uniform margins. For finitely many pairs one takes the largest constants, and a compact family is covered by finitely many pairs.
4. **Proposition 6.1.** The Chern character is tested on all product cycles, where some pins run over the whole surface and the others move with the fluxes along a torus. These cycles generate the homology, but that fact is not stated in Lean. The smoothness is stated in the period coordinates of the flux, which run over the cover of the torus of fluxes. A gauge transformation identifies the ground spaces at two fluxes that differ by a form with integral periods. The library proves this (`gauge_ground` in `LaughlinBerry/Protect.lean`), but it is not one of the compared statements. The descent to the symmetric product is stated for fixed flux: the holomorphic frames depend only on the divisor of the pins.
5. **Errors.** "Up to a rapidly small error" means a bound $C/L^m$ for every $m$ and all $L \ge L_0$, where $C$ and $L_0$ depend on $m$, on `A`, on the number $k$ of pins, on the surface and on the fixed discs, compact sets, forms and braid.
6. **Lemmas.** Lemmas 2.1, 3.2, 7.1, 9.1 and 9.2 are steps of the proofs and are not compared. The library proves what the theorems need of them, in other forms: `bergman_decay_family` and `ker_limit` for Lemma 2.1, `small_form2`, `form4_bound` and `small_form6` for Lemma 3.2, `exists_localGen` and `exists_pinGen` for Lemma 7.1, `singlePin` for Lemma 9.1, and `contraction_disc` for Lemma 9.2.
7. **No dynamics.** As in the paper, the theorems are about the transport by the projected connection. They say nothing about a finite driving time.

## How the proofs are organized

| Library | Content |
| --- | --- |
| `LaughlinGap` | The planar inequality with its finite certificate, the lift to the Fock space, and the gap for abstract systems that are close to the plane (Sections 3 to 5) |
| `LaughlinSurface` | Analysis on surfaces: the decay of the Bergman kernel, local comparison with the plane, the line $\mathcal{L}(-p)$, and Theorems 3.1 and 5.1 |
| `LaughlinBerry` | Sections 6 to 10, and the $L^2$ estimate for $\bar\partial$ (`DbarL2`) |

| Paper | Main files in `LaughlinBerry/` |
| --- | --- |
| Section 6 | `Poisson`, `PointFamily`, `Reciprocity`, `PointDegree`, `Ranks`, `PinBundle`, `PinConn`, `ChernWeil`, `CycleChern`, `PinDegree`, `HoloFrame` |
| Section 7 | `Net`, `Propagation`, `Filter`, `Spectral`, `Solve`, `LocalHam`, `Generators`, `PinMotion` |
| Section 8, genus at least two | `FluxCurv`, `TwoForm`, `HigherGenus`, `Heisenberg`, `Protect`, `Response` |
| Section 8, genus one | `FlatTorus`, `FlatStart`, `FlatShift`, `FlatPath`, `Stretch` |
| Section 9 | `Contraction`, `Mass`, `BraidForm`, `BraidTransport` |
| Section 10 | `Charge` |

## Where the Lean proof differs from the paper

1. **Local terms (Section 7).** The paper writes the number operator of the lowest level with Fourier series. In Lean it is the integral of $a^*(k_z)a(k_z)$ over the surface, cell by cell.
2. **Derivatives in the flux (Section 7).** All flux derivatives of the projection to the lowest level are products of bounded operators, by two identities for the projection and the solution operator of $\bar\partial$ (`KernelFamily`).
3. **Genus at least two (Section 8).** The paper compares the curvature in parallel frames. In Lean only the traces of the curvature and of its square are compared, and their means come from the first two Chern characters.
4. **Genus one (Section 8).** The path of metrics starts at the flat metric in the same conformal class. The bootstrap works directly with the curvature, and at the flat metric it uses two magnetic translations and no loops of fluxes.
5. **The mass of a collision (Section 9).** The paper uses the integral $-N - g/3$. In Lean the difference of two degrees is counted with the contraction by one electron. It is injective except where the moving pin meets the point, by hypothesis (a) for $p = -1$.
6. **Braids (Section 9).** The paper writes a braid as a word in half turns. In Lean the braid is closed by straight exchanges, which retrace their own path of divisors, and the loop is filled by a cone.
7. **The charge (Section 10).** The deficit of three pins at one point is $N - (N - 1) = 1$, and moving one pin of a separated triple shows that every pin has the same share.
8. **The bundle over the pins (Section 6).** The paper pulls back the normalized Picard family. In Lean the bundle for moving pins is the image of the bundle for pins at a fixed point under multiplication by functions with one zero and one pole.

None of these changes a statement of the paper.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
