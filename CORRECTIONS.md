# Mathematical corrections and proof differences

The comparison is with [arXiv:1901.03117v3](https://arxiv.org/pdf/1901.03117v3). The entries distinguish printed issues, alternative proofs and limitations of the formalised scope. The principal Theorem 1.6 retains its parameter range and conclusions.

## C01 — Weyl normalization

**Location.** §2, p. 6, relation between matrix and eigenvalue density constants.

**Printed issue.** The displayed ratio does not agree with the independent-entry complex Hermitian Lebesgue measure and decreasing eigenvalue chamber used in the paper.

**Formulation.** The Weyl factor is `π^d / ∏_{j=0}^{N−1} j!`, where `d=N(N−1)/2`. The ratio of the matrix normalizing constant to the eigenvalue normalizing constant is its reciprocal.

**Justification and implementation.** `OV.MatrixModel.weylConstant_eq` checks this constant for the actual entry chart. `InverseWishart.NativeReuseCheck.finiteWeylFormula` supplies the corresponding measure identity. At rank three the reciprocal is `2/π³`.

**Effect.** The constant cancels in the normalized law. The finite spectral identification and Theorem 1.6 use that normalized law.

## C02 — Monic Bessel backward shift and norm-product indices

**Location.** §2, p. 6, backward-shift equation and expanded normalizer.

**Printed issue.** The displayed shift coefficient and the indices in the expanded normalizer are inconsistent with the monic differential operator and the preceding product of squared norms.

**Formulation.** The monic shift coefficient is `n−ν−2N`. The expanded norm product is indexed by `n=0,…,N−1`.

**Justification and implementation.** The leading term of `x²p′+[(-ν−2N)x+2]p` gives the coefficient. `hasDerivAt_besselBackwardShift` checks the weighted differential identity for an arbitrary polynomial on the positive axis. Identification of the result with the next orthogonal Bessel polynomial and the expanded norm product is outside the formalised scope.

**Effect.** Proposition 2.1 is proved through the normalized reciprocal interlacing integral, independently of this polynomial identification.

## C03 — Border-integral constant

**Location.** Corollary 2.5, p. 9.

**Printed issue.** The ratio of density constants is reversed.

**Formulation.** If `C_N f_N` is the normalized density, integration of `f_{N+1}` over the added border gives `(C_N/C_{N+1}) f_N`.

**Justification and implementation.** Multiplying by `C_{N+1}` must recover the rank-`N` normalized marginal. `matrixCornerConsistency` proves the normalized measure identity. The corrected pointwise raw integral at every fixed corner has no standalone proof here.

**Effect.** The normalized matrix consistency used for the infinite law is fully proved.

## C04 — Laguerre summand and reciprocal ordering

**Location.** §4, pp. 12–13, finite Laguerre kernel and equation (4.1).

**Printed issue.** The norm in the Laguerre sum is printed with the rank index instead of the summation index. On decreasing rows, taking reciprocals also reverses the coordinate order.

**Formulation.** The summand at degree `i` uses `‖L_i^ν‖²=i!Γ(i+ν+1)`. The reciprocal row map reverses its labels. The scaled kernel is `2/(Nxy) · L_N^ν(2/(Nx),2/(Ny))`.

**Justification and implementation.** `laguerreOrthogonality` proves the exact norms. `laguerreEigenvalueLaw_map_reciprocalReverse` checks the ordered pushforward, and `finiteInverseLaguerreCorrelation` gives its factorial correlations. Permuting labels preserves the configuration.

**Effect.** The limit kernel retains the exact `8/x` scaling of Theorem 1.6.

## C05 — Degree-zero term and positive integration domains

**Location.** §5, pp. 14–17, proof of Proposition 5.2.

**Printed issue.** The singular wavefunction bounds involve `1/n` and require a separate treatment of degree zero. Empty positive-domain integration regions and the logarithmic primitive also require explicit conventions.

**Formulation.** Use the estimates for `n≥1` and `x>0`. Bound the degree-zero contribution by `1/R` using its unit integral. Integrate only on the stated positive regions. The primitive at a positive cutoff `l` is `∫₀ˡ −log x dx=−l log l+l`.

**Justification and implementation.** `UniformSmallParticles.lean` separates degree zero, and `SmallParticleEstimates.lean` provides the closed forms of Propositions 5.1–5.2 and Lemma 5.4. The bounds are uniform in degree and rank for each fixed `ν>−1`.

**Effect.** These estimates give the first-order and quadratic cutoff control used to remove the mass defects.

## C06 — Cutoffs in the finiteness argument

**Location.** Proposition 7.4, pp. 21–22.

**Printed issue.** Replacing the limiting largest-particle cutoff by finite-rank cutoffs requires an eventual inequality and a liminf. A sum cut by the largest particle is bounded by the sum of individually truncated particles.

**Formulation.** Work on `α₁<R`, use eventual `α₁,N<R`, and apply Fatou with the appropriate inequalities.

**Justification and implementation.** The checked proof obtains an almost-sure finite real trace limit directly from `spectralMixingRecovery` and `Recovers`. `recovered_massDefects_eq_zero` then uses positive cutoff sums and Fatou to prove the trace identity. The stronger truncated expectation calculation from the paper is outside the exported results.

**Effect.** The stated almost-sure finiteness and the conclusion `γ₁=Σα⁺` are proved without a global first-moment assumption.

## C07 — Configurations, determinant kernels and mixture tests

**Location.** §1.4, p. 4, and Theorem 3.2, p. 11.

**Printed issue.** Infinite configurations need locally finite counting measures. The determinantal identities use a fixed reference measure and allow gauge-equivalent kernels. Iterated integrals of arbitrary signed Borel functions need integrability.

**Formulation.** Count configurations on compact subsets of the open positive axis. Specify Lebesgue reference measure and the displayed kernel. Express the mixture as equality of measures, which gives iterated integration for nonnegative or integrable functions.

**Justification and implementation.** `positiveConfiguration_finiteOnCompacts`, `measurable_positiveConfiguration` and `factorialMeasure_eq_bind_pointFactorialMeasure` supply the counting interpretation. `IsSpectralMixing` is equality of the integrated kernel with the original matrix measure.

**Effect.** The support and determinant identities apply to the same probability mixing measure.

## C08 — Citation for first-correlation convergence

**Location.** Proof of Proposition 6.2, p. 18.

**Printed issue.** The cited first-correlation convergence comes from Proposition 4.2.

**Formulation and implementation.** `correlationIntegral_tendsto_of_hardEdge` gives convergence against compact tests. The specialized mass-defect proof also uses the uniform small-particle estimate directly.

**Effect.** The conclusion `γ₂=0` is fully proved.

## P01 — Alternative proofs of external inputs

**Locations.** Proposition 2.1, Proposition 4.4, and Lemma 5.3.

The finite consistency proof uses a reciprocal form of Neretin's interlacing integral. Infinite Bessel cardinality follows from diagonal mass divergence and the variance bound supplied by the first two factorial correlations. The fixed-window wavefunction bound follows from the Laguerre ODE and an energy estimate. These are checked routes to the statements used in the paper, with the same parameter range and normalization.

## S01 — Extent of formalisation

Proposition 4.2 has checked kernel limits, all-order correlation limits and the inverse-Bessel factorial law used in Theorem 1.6. Its separate weak convergence of laws on configuration space and law-level reciprocal identification with the ordinary Bessel process remain unformalised.

Corollary 2.5's raw pointwise identity, the general criteria of Propositions 6.1 and 7.2, and the full continuous-test identity of Lemma 7.3 remain outside the exported scope. Lemma 7.3's displayed index beginning at zero can be read with consistent indexing and the continuous extension `Φ(0)=0` for zero-padded rows. The alternative arguments and other ensembles in Remarks 1.3, 2.2, 2.4, 4.3 and 5.5 are outside this formalisation. [CORRESPONDENCE.md](CORRESPONDENCE.md) records the exact coverage.
