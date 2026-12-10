# Verification report

The mathematical source is arXiv:1901.03117v3. `verification/source.json` identifies this package by the executable-token digests of its Lean files. The public dependency revisions are fixed in the root and native lockfiles. [Source ledger](verification/source.json) · [Statement contracts](verification/statements.json)

## Clean-checkout build and compilation checks

On 10 December 2026, source commit `d2ee63e3e04438f424ae90474512afb9c0e7f612` was cloned into a fresh isolated Linux x86_64 checkout. The root project used Lean v4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`); the native project used Lean v4.36.0-rc2 (`b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a`). The exact public dependency revisions remain in the lockfiles. Each graph used `LEAN_NUM_THREADS=2`, within a four-core, 16 GiB allocation.

| Directory | Command | Exit | Seconds |
| --- | --- | --- | --- |
| `.` | `lake build` | 0 | 116.575 |
| `.` | `lake env lean comparators/analysis/Solution.lean` | 0 | 12.339 |
| `verification/native` | `lake build` | 0 | 936.605 |
| `verification/native` | `lake env lean ../Check.lean` | 0 | 4.499 |
| `verification/native` | `lake build Finite` | 0 | 14.586 |
| `verification/native` | `lake env lean ../../comparators/matrix/Solution.lean` | 0 | 4.164 |

Both package build graphs and the bundled companion inputs compiled freshly. Public dependency sources were fetched at their pinned revisions. The two `lake exe cache get` download attempts encountered HTTP 403 from `cache.mathlib.org` and were stopped with launcher status 143. Exact-version public dependency build caches were used instead, after checking their revisions and clean tracked source. No project or companion build outputs were copied. Lean search paths were confined to this checkout and the pinned toolchains.

`verification/Check.lean` successfully consumed the exact principal theorem, classification and ergodic approximation types. It printed exactly `propext`, `Classical.choice` and `Quot.sound` for the principal theorem, classification and weak spectral recovery exports. Both solution fixtures passed ordinary Lean elaboration. These checks are not new Comparator runs or independent kernel checks. Compilation does not itself establish agreement with the paper.

The Lean sources, theorem types, proofs, Lake configurations, dependency pins and historical evidence are unchanged from the tested source commit. Deprecation warnings were retained. [Build and axiom excerpts](verification/evidence/cloud-build.txt) · [Source-bound commands, versions, statuses and log hashes](verification/evidence/cloud-build.json)

## Source and reproducibility checks

Lightweight checks verified file hashes, all 626 Lean executable-token contracts, all 18 challenge signatures, local imports, dependency paths and pins, documentation links, designated challenge placeholders and historical evidence digests. All 625 retained historical source bindings match their executable-token hashes. The source and comparator types retain the historically checked mathematical content.

The first inventory check after dependency restoration failed because its symlink scan traversed ignored dependency caches. The checking script now prunes `.lake`, `.git` and `__pycache__` before examining the release payload. It continues to reject payload symlinks. Four focused regression cases passed: an ignored cache symlink, a worktree metadata file, a payload file symlink and a payload directory symlink. The corrected inventory check passed. This change affects checking infrastructure only.

The historical Comparator evidence below covers its preceding checked layouts. Its source bindings and this fresh compilation support correspondence with the packaged source, but do not constitute a new Comparator run, independent kernel replay or fresh statement audit. The partial scope of Proposition 4.2 and other mathematical limitations remain in [CORRESPONDENCE.md](CORRESPONDENCE.md).

## Historical evidence

The following checks completed before this package was assembled. The excerpts preserve their reported verdicts and checker qualifications.

| Check | Recorded result | Evidence |
| --- | --- | --- |
| Production library on Lean v4.35.0 | Build passed, exit 0, 3,233 Lake jobs. | [Build](verification/evidence/production-build.txt) · [Exit](verification/evidence/production-exit.txt) |
| Analytic Comparator on Lean v4.35.0 | All ten configured statements, axiom policy and kernel acceptance passed, exit 0. | [Verdicts](verification/evidence/analysis-verdict.txt) · [Exit](verification/evidence/analysis-exit.txt) |
| Matrix Comparator on Lean v4.36.0-rc2 | The eight configured statements, axiom policy and default kernel acceptance passed on the exact exported environments, exit 0. The exports came from a sandboxed source build. | [Verdict](verification/evidence/matrix-verdict.txt) · [Exit](verification/evidence/matrix-exit.txt) |
| Additional matrix kernel checks | Lean paranoid, lean4lean, nanoda, con-leche, con-ron and Lean default accepted the same solution export, exit 0. | [Kernels](verification/evidence/matrix-kernels.txt) · [Exit](verification/evidence/matrix-kernels-exit.txt) |

The analytic run also records acceptance by all six kernels. The matrix log states that con-leche and con-ron modelled one `Lean.Syntax` inductive block in-process and checked the generated declarations. That checker qualification is retained verbatim.

The recorded axiom set is `propext`, `Classical.choice` and `Quot.sound`. The principal theorem has no unproved external mathematical premise beyond its parameter hypothesis. Supporting conditional reductions remain explicit in their theorem types. [Correspondence](CORRESPONDENCE.md)

## Earlier unsuccessful invocations

The first sandbox invocation exited 1 because `/run/user` was absent on the host. The subsequent wrapper masked the whole `/run` directory and preserved Bubblewrap's other restrictions. [Startup failure](verification/evidence/sandbox-failure.txt)

The original analytic and matrix Comparator invocations printed accepted verdicts, but their outer launchers exited 2 after a launcher script was edited during execution. Those invocations did not record the child exit status. The complete analytic rerun recorded exit 0. The matrix export comparison recorded exit 0 separately. The outer command service reported status 1 for the two matrix export sessions while their direct child-status files recorded exit 0. The successful results above use those direct checker statuses and verdicts.

## Evidence excerpts

The historical text excerpts select build completion lines, checker verdicts, the reported axioms and substantive checker qualifications. Compilation progress, host paths, private source-control identifiers and execution narratives were omitted. The raw logs are preserved separately from this distribution. `archival-hashes.json` records the original log byte digests and the excerpt byte digests. The historical source binding lists the executable-token identities of the retained sources. The binary proof exports are not included. [Evidence hashes](verification/evidence/archival-hashes.json)

The clean-build evidence separately records this repository's tested source commit, commands, statuses, versions and raw-log hashes. Its text excerpt contains build completion lines and the complete exact-type consumer output; compilation progress and host paths are omitted.

The exact 18 targets and the partial scope of Proposition 4.2 are described in [CORRESPONDENCE.md](CORRESPONDENCE.md). The reproduction commands and sandbox requirements are in [VERIFICATION.md](VERIFICATION.md).
