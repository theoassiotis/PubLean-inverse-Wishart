# Dependencies

The root project uses Lean v4.35.0 and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. Its exact toolchain and transitive public revisions are in `lean-toolchain` and `lake-manifest.json`.

The combined matrix theorem uses Lean v4.36.0-rc2 and Mathlib revision `7bcc5e95ffc0d80d94adc6f17715f224d59d209b`. The separate receiving configuration and lockfile in `verification/native/` preserve this graph and resolve their source directly from `vendor/`. Its build exports the main matrix theorem. The Comparator scripts stage isolated copies from the same bundled source.

## Included companion code

| Directory | Mathematical role |
| --- | --- |
| `vendor/RandomEntire/OV` | Hermitian spectra, Weyl integration, normalized matrix and eigenvalue laws, consistency, projective limits, and matrix/array correspondence. |
| `vendor/OrbitalBeta/OrbitalBeta` | Dixon–Anderson boundary classification, measurable recovery, characteristic products and pure diagonal laws. |
| `vendor/OrbitalBeta/OrbitalBetaRandomEntire` | Compatibility between the generic orbital boundary and the complex Hermitian matrix model. |
| `vendor/DetStructures/DetStructures` | Determinantal identities used by the companion graph. |
| `vendor/LaguerreIntertwinings/LaguerreGeneral` and `LaguerrePilot` | Polynomial and interlacing calculations required by the orbital boundary. |
| `vendor/MatrixBougerol/MatrixBougerol` | Supporting chamber and matrix calculations. |

The included source preserves its namespaces and import paths. The compatibility changes needed at Lean v4.36.0-rc2 are included in the bundled source. No companion source is fetched from another repository during the build. Public Lean and Mathlib dependencies need network access on first setup unless already cached.

The mathematical source inventory and hashes are in `verification/lean-sources.json`. `verification/source.json` identifies the source package and pinned public dependencies. [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md) describes retained notices.
