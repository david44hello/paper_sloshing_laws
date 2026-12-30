# No Deeply Submerged Porous Baffle Can Overdamp Sloshing Waves, Whatever Its Resistance

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/GDJRV.VRVQQ  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25769720  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25769719

## Abstract

How much damping can a porous baffle give to a sloshing liquid, and how does the liquid act on the vehicle that carries it? We prove five laws for linear, inviscid, irrotational waves with a flat free surface in bounded three-dimensional containers of general shape. (1) The lowest sloshing frequency in a given direction has a ceiling that sharpens Troesch's classical bound by the impulsive mass of the liquid. The mass that sloshes in this mode is bounded from both sides. A family of hyperboloids attains these bounds. (2) Over an uneven Lipschitz bottom, every sloshing eigenvalue has a lower bound at every depth, computed from a two-dimensional problem on the free surface; it is exact for vertical cylinders. (3) Let a porous baffle leave the liquid connected, and let κ be the largest ratio of the kinetic energies that the same surface potential produces without the baffle and with a solid baffle in its place. Then every oscillating mode has a damping ratio ζ ≤ (√κ − 1)/2, whatever the resistance of the baffle. For a submerged baffle, κ < 9 excludes overdamped sloshing modes away from the relaxation spectrum of the baffle, and the number 9 is sharp. If the walls above the baffle do not overhang, every baffle deeper than 1/(8λ) satisfies this condition, where λ is the lowest sloshing eigenvalue with the solid baffle. (4) When the tank moves freely with a rigid vehicle, the ratios of the coupled to the uncoupled squared frequencies, multiplied over all modes, obey exact formulas in terms of inertia and stiffness, for one and three degrees of freedom and for statically stable vehicles with six. (5) The dissipation of a porous baffle, integrated over all frequencies with the weights ω⁻¹ and ω⁻³, does not depend on its resistance. A very resistant baffle without inertia moves dissipation to high frequencies and does not remove it. Simulations illustrate the laws, and we compare the first and the third with published predictions for spherical tanks and with 87 NASA measurements of ring baffles.

## Contents

- `paper/sloshing_laws_v1.pdf`: the paper (v1, 36 pages).
- `paper/sloshing_laws_v1.tex`: its LaTeX source.
- `paper/fig1_law1_enclosure.pdf, paper/fig2_law2_thomson.pdf, paper/fig3_law3_damping.pdf, paper/fig4_law4_vehicle.pdf, paper/fig5_law5_kk_rules.pdf`: the figures.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 21:50:10 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982218** (`2026-12-29 22:41:59 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
