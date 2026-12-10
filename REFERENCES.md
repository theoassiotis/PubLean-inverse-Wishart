# Mathematical references

The principal source is Theodoros Assiotis, *Ergodic Decomposition for Inverse Wishart Measures on Infinite Positive-Definite Matrices*, SIGMA 15 (2019), 067, 24 pages, [arXiv:1901.03117v3](https://arxiv.org/abs/1901.03117v3), [DOI 10.3842/SIGMA.2019.067](https://doi.org/10.3842/SIGMA.2019.067).

The formalisation follows the finite consistency, ergodic approximation, hard-edge analysis and small-particle argument described in that paper. Its bibliography contains the detailed references for the following mathematical inputs.

| Topic | Reference in the paper and formal implementation |
| --- | --- |
| Olshanski–Vershik classification and approximation | Pickrell, Olshanski–Vershik, and Borodin–Olshanski, as cited in Theorems 1.1 and 3.2. The bundled orbital and matrix libraries supply checked generic classification and recovery. |
| Finite interlacing integral | Neretin's finite interlacing integral supplies the alternative proof of inverse-Laguerre consistency in the bundled matrix library. |
| Bessel polynomials | Koekoek–Swarttouw, Chapter 9.13, cited in §2. The included backward-shift differential identity is separate from the consistency proof. |
| Laguerre hard-edge limit | The Laguerre-to-Bessel scaling cited in Proposition 4.2. The local proof derives the compact-uniform limit from the normalized polynomial coefficients and a mesh-integral limit. |
| Uniform Laguerre wavefunction bounds | Szegő, *Orthogonal Polynomials*, cited in Lemma 5.3. The included proof uses the Laguerre differential equation and a checked energy estimate. |
| Bessel determinantal process | Tracy–Widom and the determinantal-process references cited in Definition 1.5 and Proposition 4.4. The required infinite-cardinality consequence is proved from diagonal mass divergence and factorial-moment bounds. |

Module documentation retains mathematical source locators. [CORRESPONDENCE.md](CORRESPONDENCE.md) maps each formalised result, and [CORRECTIONS.md](CORRECTIONS.md) explains differences in formulation and proof.
