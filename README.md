# CircuitLowerBoundsSurvey

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24715020.svg)](https://doi.org/10.5281/zenodo.24715020) [![Kernel certificate](https://github.com/BenFrohman/./actions/workflows/kernel-certificate.yml/badge.svg?branch=main)](https://github.com/BenFrohman/./actions/workflows/kernel-certificate.yml) [![Layout and headers](https://github.com/BenFrohman/./actions/workflows/layout.yml/badge.svg?branch=main)](https://github.com/BenFrohman/./actions/workflows/layout.yml) [![Truth gate](https://github.com/BenFrohman/./actions/workflows/truth-gate.yml/badge.svg?branch=main)](https://github.com/BenFrohman/./actions/workflows/truth-gate.yml) [![License: Apache-2.0](https://img.shields.io/badge/License-Apache%202.0-blue.svg)](LICENSE) [![ORCID](https://img.shields.io/badge/ORCID-0009--0006--7068--3718-brightgreen.svg)](https://orcid.org/0009-0006-7068-3718)

Author: [Benjamin Stanley Frohman](https://orcid.org/0009-0006-7068-3718) (ORCID 0009-0006-7068-3718). Licensed under [Apache-2.0](LICENSE); see [NOTICE](NOTICE) and [CITATION.cff](CITATION.cff). Zenodo DOI: [10.5281/zenodo.24715020](https://doi.org/10.5281/zenodo.24715020).


Expository notes and a Lean 4 model of the Range Avoidance reduction to circuit lower bounds.
Author: Benjamin Stanley Frohman (ORCID 0009-0006-7068-3718). Lean code: Apache-2.0.

* `paper/RangeAvoidanceSurvey.tex`: the note "Range Avoidance and Frontier Circuit Lower Bounds".
  It records results of Chen–Hirahara–Ren and Li (STOC 2024) and Korten; it proves nothing new
  about complexity classes.
* `RangeAvoidance/Reduction.lean`: a finite combinatorial model of Section 1. It proves, with no
  `sorry` and no axioms beyond `propext`, `Classical.choice`, `Quot.sound`:
  * `S2E_circuit_lower_bound`: for `n ≥ 16` and `s = ⌊2^n/(2n)⌋` there is a truth-table generator
    `G_n : {0,1}^m → {0,1}^(2^n)` with `m < 2^n` whose range is exactly the truth tables of
    size-`s` circuits, and for every Avoid solver `A`, `A(G_n)` is the truth table of no size-`s`
    circuit;
  * `poly_encoding_exists`, `NP_circuit_lower_bound_from_succinct_avoid`: the succinct analogue
    for circuits of size `n^k`.
  Uniformity, running time, `FS₂P`, `S₂E`, `NP` and `P/poly` are not modelled.
* `RangeAvoidance/Semantics.lean`: semantics lock for the two items of Section 2 of the paper (version 1.0.1, `paper/RangeAvoidanceSurvey.tex`), approved by the author on 2 December 2026; `truth-gate.lock.json` pins the paper hashes and is checked by the Truth gate workflow.

Build: `lake exe cache get && lake build` (toolchain from `lean-toolchain`). The certificate is
the artifact of the `Kernel certificate` GitHub Actions workflow.
