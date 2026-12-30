<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

**Scope.** The full geometric statements of Master Lemma 0, Laws 1–5, Proposition 1 and Corollary 1 remain open in Lean. The library proves the implications in the models below. Starting from a tank alone would also require the construction and identification of its Sobolev spaces, traces, spectra and geometric data. These are application hypotheses. The reading guide describes the remaining inputs. There are no custom Lean axioms.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | The kernel accepted the proofs. | Passed |
| nanoda | A second kernel accepted the exported proofs. | Passed |
| Comparator | The proved results match the stated Lean declarations in Challenge.lean. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_sloshing_laws/
<!-- LIVE-LINKS-END -->

# Sloshing laws in Lean 4

**No Deeply Submerged Porous Baffle Can Overdamp Sloshing Waves, Whatever Its Resistance**  
Dave Goel  
Theorem numbers as in version 1 of the paper.

24 of 233 checked statements are proved unconditionally (coordinate and modal examples, hyperboloid and compartment calculations, column weight estimates, Hardy bounds, disk and radial identities, operator convergence and separation of sets), and 209 (the analytical statements for Master Lemma 0, Laws 1–5, Proposition 1 and Corollary 1) are proved given the model and analytical hypotheses in their Lean types. The external inputs are not proved here. The physical regime assumes positive density, gravity, resistance, and positive levels in every reciprocal eigenvalue formula. These counts follow the claim map classifications PROVED and PROVED GIVEN. Each statement retains its mathematical domain. The second group includes intermediate results classified by the model in which they are used.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_sloshing_laws).

## What the proofs establish

| Result | Formal result and its scope |
|---|---|
| Master Lemma 0 | Orthogonal splitting, jump compliance, inertial correction, spectral representation and analytic Fredholm reduction. The weak solution uses bounded traces and a positive inertia operator. The combined jump and inertial energy theorems assume scalar spectral calculus throughout. The mass formula uses a lift of the given jump. The coupling construction uses an injective weight and a dense weighted jump range. For the Fredholm result the uniform lifting estimate follows either from separated surfaces with the Sobolev and compactness data of the slit, or from the uniform lower bound on inertia. |
| Law 1 | Frequency and modal mass inequalities, cases of equality, hyperboloid identities and compartment estimates. The trace model uses a complete orthonormal basis of weak eigenfunctions. The combined ceiling theorem uses positive density, a unit direction, a nonzero coordinate trace, integrable positive depth in a finite nonzero volume and the gradient and trace identities for a coordinate-times-depth test. The geometric examples require the indicated Green and surface integral identities, the odd fundamental mode of Kulczycki and Kwaśnicki, and the local compartment measures. |
| Law 2 | Variational enclosure, column integration, weighted shoreline estimates, cylinder formula, shallow error and capillary floor. Supply the volume and surface representations, weak derivatives on smooth tests, complete weighted spaces with bounded trace maps, geometric and angular reductions on the collars, and the indicated spectral levels. The separated cylinder uses the corresponding horizontal modes and trial functions. The surface tension argument uses the sign of the boundary term, the appropriate density result and the Rayleigh infima. For free contact additionally assume that the free surface is connected. This identifies the mean-zero gradient infimum with the first positive Neumann eigenvalue. The pinned bound uses its own infimum. |
| Law 3 | The oscillatory estimate bounds damping and the modulus of damped roots. For nonnegative relaxation and rigid compliance, positive gravity and coupling norm squared at most the spread minus one, spread below nine forces positive signature and excludes Jordan chains at regular negative roots outside the relaxation spectrum. The geometric bounds require trial extensions, weak boundary integration and chart estimates. |
| Proposition 1 | Cubic dispersion law, discriminant, triple root and exact resistance interval in the separated cylinder model with one common scalar resistance and zero additional screen inertance. The weak geometric problem must admit that separation. The identification of the first wavenumber with the first positive derivative zero of the order-one Bessel function divided by the radius is external. |
| Corollary 1 | For submerged screens with uniform pure Darcy resistance, the infimum of energy spreads admitting a regular negative-signature root at some positive resistance is nine in a class with a finite energy-ratio supremum for each member and the stated rigid representations and annular families. The comparison uses two disk energy expansions and restriction to the top cylinder. The crossing proof needs the disk modes, a dense smooth core in the first angular harmonic with the disk trace identity, full-space jump comparison, gluing, identification of the full regular set and intertwining of a reducing harmonic across the gap. The cutoff approximation and convergence of the compressed operators are proved. The three simple crossings persist uniformly on compact interior resistance intervals. Two orthogonal reducing copies give two independent kernel directions. A separate scalar proof assumes regular tests and local approximations including the spread bound. |
| Law 4 | The scalar active levels interlace strictly for a free vehicle with zero restoring stiffness. The three- and six-coordinate results order levels with multiplicity. All three cases have product formulas. The reciprocal sums concern one and three coordinates. With three cyclic and three restored coordinates, the six-coordinate system has a three-dimensional zero space. The coefficient calculation uses a weak Steklov basis, centered principal axes, surface pairings, surge and sway traces x and y, zero heave trace and the work identities of the rigid potentials. It yields square-summable rows, zero cyclic displacement coupling and the static and kinetic form identities. Given positive inertia, restored stability and ordered positive fixed squared frequencies tending to infinity, the sheared modal problem has a complete real kinetic eigenbasis. Identification with the physical motion is an input. |
| Law 5 | The weighted jump model gives passivity, low-frequency expansion, positive-axis complex mass limit, moment identities and a migration theorem for pure Darcy resistance. Only the excess inverse-frequency mass moves to the positive rescaled frequencies. That excess can be zero. The first two moments and the pure Darcy limit do not require finite spread. The limit uses a drive in the range of an injective trace embedding. A jump-free representative supplies the required lift. For the dark-mode conclusions the paper additionally assumes submergence or uniformly positive inertia as in (0.4). The Lean dark-mode and singular-continuity results use positive gravity, bounded normalized coupling, a self-adjoint square root of the positive relaxation operator, compact trace and boundary inversion. Physical applications need the weak pressure and force pairings, the identification of the jump and trace operators, scalar spectral calculus and a Herglotz representation. The boundary inversion law used in the modal proofs follows from the general representation under the stated continuation and frequency matching conditions. |

The [reading guide](WHAT_TO_READ.md) describes the arguments and identifies the external inputs. The [claim map](CLAIM_MAP.tsv) links individual statements to their Lean names. The bisected-disk ratio is certified to round to 0.27949. The decimal illustrations of the separated disk thresholds and roots in Proposition 1 are outside the formalization. The proofs do not certify the simulations, physical measurements or numerical comparisons in the simulation section.

## How to verify

Install Lean through elan, Git, Python 3 and Bash. Work in this directory with the toolchain pinned by `lean-toolchain` and the packages in `lake-manifest.json`.

```sh
bash scripts/check.sh
lake --no-cache comparator
```

The first command builds the solution, checks the target inventory, and compares the axiom reports with [AUDIT.md](AUDIT.md). A successful run reports that all targets use only allowed kernel axioms. The second checks the proofs against independent statements. The comparison file [Challenge.lean](Challenge.lean) intentionally leaves the proof bodies open. The proof modules do not import that file.

Lean 4 provides the kernel and build system. Mathlib supplies the mathematical library. Lake Comparator checks the designated formal statements. NanoDa provides a separate kernel implementation for checking proof exports.

The axiom check concerns the proof of each stated implication. It does not establish the hypotheses of that implication for a particular tank.

Copyright (C) Dave Goel 2026–now. All rights reserved. See the [license](../LICENSE).
