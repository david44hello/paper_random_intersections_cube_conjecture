# Third-party sources

The modules under `Midpoint/External/TauCeti` contain selected declarations from
[Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/8da081f38942c3b2b4930ac863f772106d6ef9d8),
copyright 2026 The Tau Ceti contributors. The [Apache 2.0 license](licenses/TauCeti-Apache-2.0.txt)
applies to that code. The extraction retains the finite product Efron–Stein
inequality, the finite product integration formula, the existence and
contact decomposition of a maximal ellipsoid,
and their dependencies. It omits unused declarations and adjusts imports
and local inner product notation to this project and Mathlib v4.37.1.
The module introductions in those files describe the upstream modules.
They mention related declarations outside this extraction. Each retained
proof is present together with its dependencies.

The files under `Midpoint/Support/CubeLocal/Brouwer/LogRank/Brouwer`
adapt the [Brouwer development from LogRank](https://github.com/sarimsarfraz/log-rank/tree/b237825eaf188a7d6307686c26705a9b7a9623ff/LogRank/Brouwer).
They preserve the [Apache 2.0 license](licenses/LogRank-Apache-2.0.txt).
The extract adjusts the module paths and imports and omits unused declarations.

`Midpoint/External/PaperLib/Geometry/Convex/MinkowskiNorm.lean` is adapted from
[Formal Papers](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/Geometry/Convex/MinkowskiNorm.lean),
under the [Apache 2.0 license](licenses/FormalPapers-Apache-2.0.txt). This version
retains the gauge norm construction and the identification of its unit ball
and omits declarations unrelated to these results.

`Midpoint/External/EmpiricalProcess/Entropy.lean` contains selected declarations
from [Lean Empirical Process](https://github.com/kajitetsuya/lean-empirical-process/blob/4e877e526d31a52bf60042dcdfa171d808966210/EmpiricalProcess/Probability/EntropyMethod.lean),
copyright 2026 Tetsuya Kaji. The same [Apache 2.0 license](licenses/TauCeti-Apache-2.0.txt)
applies. The adapted file retains the proof of entropy tensorization,
changes the imports and module header, and omits unrelated results.

`Midpoint/External/KLS` contains the one-dimensional and finite-product
Prékopa–Leindler arguments from the
[KLS contribution to Lean Pool](https://github.com/LeanPool/lean-pool/tree/ede55b0455a05c132cc423ba48e64d36c0958b00/LeanPool/KLS/FunctionalInequalities/Probability),
copyright 2026 kls-lean contributors. The
[Apache 2.0 license](licenses/LeanPool-Apache-2.0.txt) applies.
The files use local module paths. The product file stops after the
finite product argument and adds a corollary about midpoints of sets.
