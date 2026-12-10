import InverseWishart.CorrelationLimit
import InverseWishart.FiniteKernelTransport
import InverseWishart.LaguerreCorrelation
import InverseWishart.BesselIntegral
import InverseWishart.BesselDiagonalMass
import InverseWishart.LaguerreHardEdge
import InverseWishart.SmallParticleEstimates

open InverseWishart InverseWishart.Draft
open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace InverseWishartComparator

theorem finiteCorrelation :
  ∀ (ν : ℝ), -1 < ν → ∀ (N : ℕ), 0 < N →
    ∀ (r : ℕ) (φ : (Fin (r + 1) → Positive) → ℝ),
      Continuous φ → HasCompactSupport φ →
      Integrable (finiteFactorialTest φ) (scaledFiniteEigenvalueLaw ν N) ∧
      Integrable (correlationTest (scaledInverseLaguerreKernel ν N) φ)
        (Measure.pi fun _ : Fin (r + 1) => positiveLebesgue) ∧
      (∫ x, finiteFactorialTest φ x ∂scaledFiniteEigenvalueLaw ν N) =
        ∫ x, correlationTest (scaledInverseLaguerreKernel ν N) φ x
          ∂(Measure.pi fun _ : Fin (r + 1) => positiveLebesgue) := finiteInverseLaguerreCorrelation

theorem besselIntegral :
  ∀ ν : ℝ, -1 < ν → ∀ x y : Positive,
    IntervalIntegrable (fun t : ℝ =>
      besselJ ν (Real.sqrt (t * x.val)) * besselJ ν (Real.sqrt (t * y.val))) volume 0 1 ∧
    besselKernel ν x y =
      (1 / 4 : ℝ) * ∫ t in (0 : ℝ)..1,
        besselJ ν (Real.sqrt (t * x.val)) * besselJ ν (Real.sqrt (t * y.val)) := besselKernelIntegralRepresentation

theorem laguerreHardEdge :
  ∀ ν : ℝ, -1 < ν → ∀ C : Set (Positive × Positive), IsCompact C →
    TendstoUniformlyOn (fun N (p : Positive × Positive) => hardEdgeLaguerreKernel ν N p.1 p.2)
      (fun p => besselKernel ν p.1 p.2) atTop C := laguerreHardEdgeLimit

theorem inverseLaguerreHardEdge :
  ∀ ν : ℝ, -1 < ν → ∀ C : Set (Positive × Positive), IsCompact C →
    TendstoUniformlyOn (fun N (p : Positive × Positive) => scaledInverseLaguerreKernel ν N p.1 p.2)
      (fun p => inverseBesselKernel ν p.1 p.2) atTop C := inverseLaguerreKernelLimit_of_hardEdge laguerreHardEdgeLimit

theorem besselDiagonalMass :
  ∀ ν : ℝ, -1 < ν →
    Tendsto (fun R : ℝ =>
      ∫ x in {x : Positive | 1 ≤ x.val ∧ x.val ≤ R}, besselKernel ν x x ∂positiveLebesgue)
        atTop atTop := besselDiagonalMassDiverges

theorem smallParticles :
  ∀ (ν : ℝ), -1 < ν → ∀ (ε : ℝ), 0 < ε →
    ∃ d : ℝ, 0 < d ∧ ∀ N : ℕ, 0 < N →
      IntegrableOn (fun x : Positive => x.val * scaledInverseLaguerreKernel ν N x x)
        {x : Positive | x.val < d} positiveLebesgue ∧
      (∫ x in {x : Positive | x.val < d}, x.val * scaledInverseLaguerreKernel ν N x x
        ∂positiveLebesgue) < ε := inverseLaguerreUniformSmallParticles

theorem wavefunctionBounds :
  ∀ (ν : ℝ), -1 < ν →
    (∀ (w : ℝ), 1 ≤ w → ∃ A : ℝ, 0 < A ∧
      ∀ (n : ℕ), 0 < n → ∀ (x : ℝ), (n : ℝ)⁻¹ ≤ x → x ≤ w →
        laguerreWavefunctionSq ν n x ≤ A * x ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ))) ∧
    (∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ), 0 < n → ∀ (x : ℝ), 0 < x → x ≤ (n : ℝ)⁻¹ →
      laguerreWavefunctionSq ν n x ≤ B * x ^ ν * (n : ℝ) ^ ν) := laguerreWavefunctionBounds

theorem laguerreTail (ν : ℝ) (hν : -1 < ν) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ N : ℕ, 0 < N →
      IntegrableOn (fun t : Positive => (1 / (N : ℝ)) * (laguerreKernel ν N t t / t.val))
        {t | R / (N : ℝ) < t.val} positiveLebesgue ∧
      (∫ t in {t : Positive | R / (N : ℝ) < t.val},
        (1 / (N : ℝ)) * (laguerreKernel ν N t t / t.val) ∂positiveLebesgue) < ε := laguerreTail_uniformSmall ν hν ε hε

theorem truncatedTrace (ν : ℝ) (hν : -1 < ν)
    (T : ℝ) (hT : 0 < T) :
    ∃ C : ℝ, ∀ N : ℕ, 0 < N →
      IntegrableOn (fun x : Positive => x.val * scaledInverseLaguerreKernel ν N x x)
        {x | x.val < T} positiveLebesgue ∧
      (∫ x in {x : Positive | x.val < T}, x.val * scaledInverseLaguerreKernel ν N x x
        ∂positiveLebesgue) ≤ C := scaledInverseLaguerre_uniformTruncatedTrace ν hν T hT

theorem correlationDensityLimit :
  ∀ (ν : ℝ), -1 < ν → ∀ (r : ℕ) (x : Fin r → Positive),
    Tendsto (fun N => Matrix.det (Matrix.of fun i j : Fin r =>
      scaledInverseLaguerreKernel ν N (x i) (x j))) atTop
      (𝓝 (Matrix.det (Matrix.of fun i j : Fin r => inverseBesselKernel ν (x i) (x j)))) := by
  intro ν hν r x
  exact tendsto_kernelDet_of_limit (inverseLaguerreKernelLimit_of_hardEdge laguerreHardEdgeLimit)
    ν hν x

end InverseWishartComparator
