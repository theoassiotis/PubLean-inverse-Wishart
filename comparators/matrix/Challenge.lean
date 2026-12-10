import InverseWishart.FiniteKernelDraft
import OV.DixonAnderson

open InverseWishart InverseWishart.Draft
open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace InverseWishartComparator

theorem theorem1_6 :
  ∀ ν : ℝ, -1 < ν →
    ∃ M : ProbabilityMeasure InfiniteHermitian, IsInverseWishart ν M ∧
      ∃ κ : Kernel Omega InfiniteHermitian, IsOVFamily κ ∧
        ∃ m : ProbabilityMeasure Omega, IsSpectralMixing κ M m ∧
          (∀ m', IsSpectralMixing κ M m' → m' = m) ∧
          (m : Measure Omega) omegaPlusZero = 1 ∧
          HasDeterminantalPositiveSpectrum m (inverseBesselKernel ν) := by
  sorry

theorem classification :
  (∃! κ : Kernel Omega InfiniteHermitian, IsOVFamily κ) ∧
  ∀ κ : Kernel Omega InfiniteHermitian, IsOVFamily κ →
    ∀ μ : Measure InfiniteHermitian, IsProbabilityMeasure μ → UnitarilyInvariant μ → Ergodic μ →
      ∃! ω : Omega, κ ω = μ := by
  sorry

theorem matrixCornerConsistency :
  ∀ ν : ℝ, -1 < ν → ∀ N : ℕ, 0 < N →
    (finiteInverseWishart ν (N + 1)).map (restrictCorner (Nat.le_succ N)) =
      finiteInverseWishart ν N := by
  sorry

theorem inverseWishartExistence :
  ∀ ν : ℝ, -1 < ν → ∃! M : ProbabilityMeasure InfiniteHermitian, IsInverseWishart ν M := by
  sorry

theorem finiteSpectrum :
  ∀ ν : ℝ, -1 < ν → ∀ N : ℕ, 0 < N →
    (finiteInverseWishart ν N).map (fun A i => eigenvalues A i) =
      inverseLaguerreEigenvalueLaw ν N := by
  sorry

theorem ergodicApproximation :
  ∀ (κ : Kernel Omega InfiniteHermitian), IsOVFamily κ →
    ∀ M : ProbabilityMeasure InfiniteHermitian, UnitarilyInvariant (M : Measure InfiniteHermitian) →
      ∃ (rN : ℕ → InfiniteHermitian → Omega) (m : ProbabilityMeasure Omega),
        (∀ N, Measurable (rN N)) ∧
        (∀ N A, (rN N A).val =
          ((alphaPlusAt N A, alphaMinusAt N A), (traceAt N A, squareTraceAt N A))) ∧
        IsSpectralMixing κ M m ∧ (∀ m', IsSpectralMixing κ M m' → m' = m) ∧
        (∃ r : InfiniteHermitian → Omega, Measurable r ∧
          (∀ᵐ A ∂(M : Measure InfiniteHermitian), Recovers A (r A)) ∧ M.map r = m) ∧
        Tendsto (fun N => M.map (rN N)) atTop (𝓝 m) := by
  sorry

theorem recoveredParameters :
  ∀ ν : ℝ, -1 < ν → ∀ M : ProbabilityMeasure InfiniteHermitian, IsInverseWishart ν M →
    ∃ r : InfiniteHermitian → Omega, Measurable r ∧
      ∀ᵐ A ∂(M : Measure InfiniteHermitian),
        Recovers A (r A) ∧ (∀ i, alphaMinus (r A) i = 0) ∧
        (∀ i, 0 < alphaPlus (r A) i) ∧ gamma2 (r A) = 0 ∧
        Summable (alphaPlus (r A)) ∧ gamma1 (r A) = ∑' i, alphaPlus (r A) i := by
  sorry

theorem eigenvalueConsistency :
  ∀ ν : ℝ, -1 < ν → ∃ μ : (N : ℕ) → ProbabilityMeasure (OV.Tuple N),
    (∀ N, (μ N : Measure (OV.Tuple N)).map OV.Tuple.x = inverseLaguerreEigenvalueLaw ν N) ∧
      ∀ N, OV.Orbital.dixonAndersonKernel N (2 / 2) (by norm_num) ∘ₘ
        (μ (N + 1) : Measure (OV.Tuple (N + 1))) = (μ N : Measure (OV.Tuple N)) := by
  sorry

end InverseWishartComparator
