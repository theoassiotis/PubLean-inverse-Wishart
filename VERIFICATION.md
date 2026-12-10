# Verification

The root library uses Lean v4.35.0. The complete matrix theorem and classification use the separate Lean v4.36.0-rc2 project in `verification/native/`. Both graphs fix Mathlib and public transitive dependencies in their lockfiles. The companion source is included under `vendor/`. [DEPENDENCIES.md](DEPENDENCIES.md)

Run the lightweight checks with Python 3.11 or newer.

```sh
python3 verification/check.py
```

This checks the file inventory, SHA-256 digests, Lean executable tokens, exact challenge signatures, permitted challenge placeholders, local imports, pinned dependencies, documentation links and evidence excerpts. It performs no Lean compilation. Working dependency caches and Git metadata are excluded from the payload scan; symlinks in the payload are rejected.

Run full verification on Linux with the pinned Lean distributions and Bubblewrap installed.

```sh
bash scripts/verify.sh
```

Run the Comparator fixtures separately, optionally requesting all bundled independent checkers.

```sh
bash scripts/verify-comparator.sh analysis --independent
bash scripts/verify-comparator.sh matrix --independent
```

Each command creates an isolated staging directory under `.lake/release-verification/`. It obtains the public Mathlib cache, builds the sources and exports the challenge and solution inside Comparator's Bubblewrap sandbox. The configurations require exactly `propext`, `Classical.choice` and `Quot.sound`. The two challenge files contain 18 intentional theorem placeholders. The solution files and mathematical source contain complete proofs.

The matrix script stages the included companion source under the same module names as the original receiving graph. It selects the graph's recorded toolchain through `lean-toolchain`. With elan installed, changing to the staging project selects that version. Direct toolchain installations must put the matching binaries on `PATH`.

On systems without `/run/user`, the included Bubblewrap wrapper masks all of `/run` in place of that absent subdirectory. The remaining Comparator namespace restrictions and mounts are preserved. A system that blocks unprivileged user namespaces needs an environment supporting Bubblewrap before these commands can run.

`verification/Check.lean` consumes the principal theorem, classification and approximation exports and prints their axiom dependencies. It runs in the native project. Historical evidence and the scope of the current package checks are in [VERIFICATION_REPORT.md](VERIFICATION_REPORT.md).
