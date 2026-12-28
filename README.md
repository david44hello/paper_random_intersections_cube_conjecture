# Random Midpoint Intersections Reduce the Symmetric Cube Conjecture and Satisfy a Sharp Local Bound Near Parallelepipeds

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/GQZWH.FDLBM  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25695130  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25694150

## Abstract

For an origin-symmetric convex body, intersect its two translates by plus and minus the midpoint of two independent uniform points, and let G be twice the logarithm of a body's volume minus the logarithm of its covariance determinant and the dimension times log 12. In each fixed dimension n at least two, we prove that near a parallelepiped the expected G of this random intersection is at most twice the original G, and that the factor two is optimal. Let p be the fraction of volume missing from a minimum-volume enclosing parallelepiped. For sufficiently small positive p, twice the original G minus the expected G is at least a dimension-dependent positive constant times p^(3/2) log(1/p), of sharp order. The weak comparison at global minimizers of G is equivalent to the sharp symmetric slicing conjecture with its equality cases in that dimension; whether this comparison holds at global minimizers remains open. We also obtain a dual entropy formula for continuous compactly supported densities using triangular matrix fields.

We further establish dimension-free estimates for both G and this random intersection comparison inside the cube [-1, 1]^n. For intersections of the cube with sparse origin-symmetric convex constraints — each involving at most k coordinates, containing the coordinate unit vectors of its own coordinate cube, and excluding at most ε(k, b) > 0 of that cube by volume, with each coordinate appearing in at most b constraints — we prove both the sharp cube bound on the isotropic constant and the random intersection comparison with quantitative gains summed over the constraints. Both inequalities are strict for every proper cut, with no restriction on dimension or total volume loss. For arbitrary origin-symmetric convex bodies in the cube missing a volume fraction p ≤ 1/2 of [-1, 1]^n, we prove a dimension-free expansion of the random intersection comparison with error O(p^β log^2(e/p)), with β = 4/3 in general and β = 8/5 for unconditional bodies. Separately, for unconditional convex bodies in [-1, 1]^n containing all coordinate unit vectors, we prove strict random intersection comparison whenever the positive missing volume fraction p = 1 - |K|/2^n is at most c n^(-1/3), together with a larger explicit lower bound in n and p alone for very small cuts. Finally, we prove sharp variance inequalities, with constants 1/6 and 2/3 in every dimension, for the conditional probabilities of single-endpoint and joint membership in an unconditional convex body given the midpoint of two independent uniform cube points. Neither global conjecture is settled in general.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_random_intersections_cube_conjecture/tree/main/lean

All 12 compared statements (Theorems 2.1, 3.1, 4.1, and 6.1–12.1 and Lemmas 3.2 and 5.1) are proved unconditionally in Lean 4 from Lean's three standard axioms alone, verified with `lake comparator` and `nanoda 0.4.32` (see [`lean/README.md`](lean/README.md) for the exact scope and build instructions).

## Contents

- `paper/random_intersections_cube_conjecture_v2.pdf`: the paper (v2, 28 pages).
- `paper/random_intersections_cube_conjecture_v2.tex`: its LaTeX source.
- `lean/`: Lean 4 formalization of the paper's theorems ([proof overview](lean/README.md)).
- `NOTICE`: third-party sources and license notices for adapted Lean modules.
- `LICENSE`: repository license terms (All rights reserved for the paper and new proof files; third-party files retain their original licenses).
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`) and new Lean proof files (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved. Third-party adapted files retain their original licenses; see [`NOTICE`](NOTICE) and `lean/licenses/`.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_random_intersections_cube_conjecture/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_random_intersections_cube_conjecture/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 18:21:32 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981876** (`2026-12-27 18:51:23 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_random_intersections_cube_conjecture/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_random_intersections_cube_conjecture/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 18:55:28 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981880** (`2026-12-27 19:25:32 UTC`)
- **`v2-lean`** — [`timestamps/v2-lean/TIMESTAMP_PROOF.md`](timestamps/v2-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2-lean/SHA256SUMS.txt`](timestamps/v2-lean/SHA256SUMS.txt) (344 files in `lean/`) | RFC 3161 (DigiCert): `2026-12-28 05:55:12 UTC` (verified) | Bitcoin (OpenTimestamps): submitted (calendar confirmation pending)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
