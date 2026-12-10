# Verification report

The mathematical source is arXiv:1901.03117v3. `verification/source.json` identifies this package by the executable-token digests of its Lean files. The public dependency revisions are fixed in the root and native lockfiles. [Source ledger](verification/source.json) · [Statement contracts](verification/statements.json)

## Checks of this package

Lightweight checks verified the file inventory and SHA-256 digests, executable-token preservation, all 18 challenge signatures, local import resolution, dependency paths and pins, documentation links, isolated challenge placeholders and the consistency of the included evidence excerpts. The shell entry points passed syntax checks. These checks used source text and package metadata.

The mathematical source and comparator types have the same executable tokens as the historically checked inputs. Mathematical comments and technical explanations are retained. Obsolete status commentary has been removed from comments using a lexer that handles nested comments and string literals. The bundled companion files contain the compatibility adjustments already used by the native receiving environment. The source ledger records the resulting public files. [Lean inventory](verification/lean-sources.json) · [Historical source binding](verification/evidence/source-binding.json)

This packaged snapshot has not received a fresh clean build, a new compiled statement check, or new Comparator or kernel runs. Its relative source layout and script entry points have been adapted for the included companion source. `verification/Check.lean` is a new consumer and has not been compiled. The other 625 Lean files have historical executable-token bindings. Historical acceptance establishes the results for the preceding checked layouts. The source identity checks support that correspondence but do not replace compilation of the packaged layout.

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

The included text files select build completion lines, checker verdicts, the reported axioms and substantive checker qualifications. Compilation progress, host paths, source-control identifiers and execution narratives were omitted. The raw logs are preserved separately from this distribution. `archival-hashes.json` records the original log byte digests and the excerpt byte digests. The historical source binding lists the executable-token identities of the retained sources. The binary proof exports are not included. [Evidence hashes](verification/evidence/archival-hashes.json)

The exact 18 targets and the partial scope of Proposition 4.2 are described in [CORRESPONDENCE.md](CORRESPONDENCE.md). The reproduction commands and sandbox requirements are in [VERIFICATION.md](VERIFICATION.md).
