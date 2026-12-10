# Ergodic decomposition for inverse Wishart measures

A Lean formalisation of [Ergodic Decomposition for Inverse Wishart Measures on Infinite Positive-Definite Matrices, arXiv:1901.03117v3](https://arxiv.org/abs/1901.03117v3).

For every real `ν > −1`, the infinite complex inverse Wishart probability has a unique spectral mixing measure on the Olshanski–Vershik parameter space. Theorem 1.6 describes that same measure. Its negative parameters vanish, every positive parameter is strictly positive, the Gaussian parameter vanishes, and the positive parameters are summable with sum `γ₁`. Their point configuration is simple and determinantal, with Lebesgue correlation kernel `8/(xy) · Jν(8/x,8/y)`.

The formalisation also proves finite matrix and eigenvalue consistency, the generic Olshanski–Vershik classification and approximation used in the proof, the Laguerre hard-edge kernel limit, and the uniform small-particle estimates.

## Main declarations

- `InverseWishart.NativeReuseCheck.theorem1_6` proves the principal theorem.
- `InverseWishart.NativeReuseCheck.ovClassification` proves the classification in Theorem 1.1.
- `InverseWishart.NativeReuseCheck.spectralMixingRecovery_weak` proves recovery, unique mixing and weak convergence of the finite parameter laws in Theorem 3.2.
- `InverseWishart.NativeReuseCheck.matrixCornerConsistency` and `inverseWishartExistence` give the finite and infinite matrix laws.

[CORRESPONDENCE.md](CORRESPONDENCE.md) gives the precise mathematical scope and source-to-Lean mapping. [CORRECTIONS.md](CORRECTIONS.md) records printed issues, alternative proofs and scope limitations.

## Build

Install [Lean using elan](https://github.com/leanprover/elan). The root `lean-toolchain` selects Lean v4.35.0, and `lake-manifest.json` fixes the public dependencies.

```sh
lake exe cache get
lake build
```

The matrix theorem uses the separately pinned Lean v4.36.0-rc2 receiving environment. Its Lake project is in `verification/native/` and resolves the bundled companion source locally. The root mathematical library and that matrix environment retain their respective toolchain and Mathlib versions. [DEPENDENCIES.md](DEPENDENCIES.md) explains the two graphs and included source.

To build the matrix theorem and its receiving checks, use the pinned native environment.

```sh
cd verification/native
lake exe cache get
lake build
```

## Verify

```sh
bash scripts/verify.sh
bash scripts/verify-comparator.sh analysis --independent
bash scripts/verify-comparator.sh matrix --independent
```

The Comparator fixtures cover 18 principal and supporting results. Their challenge placeholders are confined to the challenge files. [VERIFICATION.md](VERIFICATION.md) describes the checks, commands and requirements. [VERIFICATION_REPORT.md](VERIFICATION_REPORT.md) identifies historical evidence and the checks performed on this source package.

## Licence

This project is licensed under the [Apache License 2.0](LICENSE). Included source retains applicable notices. [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md) gives the attribution and dependency information.

[Citation](CITATION.cff) · [Mathematical references](REFERENCES.md)
