import Finite
import NativeTheorem
import NativeClassification
import InverseWishart.SmallParticleEstimates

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
          HasDeterminantalPositiveSpectrum m (inverseBesselKernel ν) := NativeReuseCheck.theorem1_6

theorem classification :
  (∃! κ : Kernel Omega InfiniteHermitian, IsOVFamily κ) ∧
  ∀ κ : Kernel Omega InfiniteHermitian, IsOVFamily κ →
    ∀ μ : Measure InfiniteHermitian, IsProbabilityMeasure μ → UnitarilyInvariant μ → Ergodic μ →
      ∃! ω : Omega, κ ω = μ := NativeReuseCheck.ovClassification

theorem matrixCornerConsistency :
  ∀ ν : ℝ, -1 < ν → ∀ N : ℕ, 0 < N →
    (finiteInverseWishart ν (N + 1)).map (restrictCorner (Nat.le_succ N)) =
      finiteInverseWishart ν N := NativeReuseCheck.matrixCornerConsistency

theorem inverseWishartExistence :
  ∀ ν : ℝ, -1 < ν → ∃! M : ProbabilityMeasure InfiniteHermitian, IsInverseWishart ν M := NativeReuseCheck.inverseWishartExistence

theorem finiteSpectrum :
  ∀ ν : ℝ, -1 < ν → ∀ N : ℕ, 0 < N →
    (finiteInverseWishart ν N).map (fun A i => eigenvalues A i) =
      inverseLaguerreEigenvalueLaw ν N := NativeReuseCheck.finiteEigenvalueIdentification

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
  intro κ hκ M hI
  rw [NativeReuseCheck.spectralKernel_unique κ hκ]
  obtain ⟨m, hm, hu, hr, hw⟩ := NativeReuseCheck.spectralMixingRecovery_weak M hI
  exact ⟨NativeReuseCheck.recoverAtRank, m, NativeReuseCheck.measurable_recoverAtRank,
    NativeReuseCheck.recoverAtRank_coordinates, hm, hu, hr, hw⟩

theorem recoveredParameters :
  ∀ ν : ℝ, -1 < ν → ∀ M : ProbabilityMeasure InfiniteHermitian, IsInverseWishart ν M →
    ∃ r : InfiniteHermitian → Omega, Measurable r ∧
      ∀ᵐ A ∂(M : Measure InfiniteHermitian),
        Recovers A (r A) ∧ (∀ i, alphaMinus (r A) i = 0) ∧
        (∀ i, 0 < alphaPlus (r A) i) ∧ gamma2 (r A) = 0 ∧
        Summable (alphaPlus (r A)) ∧ gamma1 (r A) = ∑' i, alphaPlus (r A) i := by
  intro ν hν M hM
  have hI := NativeReuseCheck.inverseWishart_invariant ν hν M hM
  obtain ⟨m, _, _, r, hr, hrec, hmap⟩ := NativeReuseCheck.spectralMixingRecovery M hI
  have hmass := recovered_massDefects_eq_zero NativeReuseCheck.finiteWeylFormula
    inverseLaguerreUniformSmallParticles hν hM hr hrec
  have hall := recovered_alphaPlus_pos_of_besselMass NativeReuseCheck.finiteWeylFormula
    laguerreHardEdgeLimit besselDiagonalMassDiverges hν hM hr hrec hmap
  have hp := (Measure.tendsto_ae_map hr.aemeasurable).eventually (hmap.symm ▸ hall)
  refine ⟨r, hr, ?_⟩
  filter_upwards [hrec, hmass, hp] with A hA hD hP
  exact ⟨hA, hD.1, hP, hD.2⟩

theorem eigenvalueConsistency :
  ∀ ν : ℝ, -1 < ν → ∃ μ : (N : ℕ) → ProbabilityMeasure (OV.Tuple N),
    (∀ N, (μ N : Measure (OV.Tuple N)).map OV.Tuple.x = inverseLaguerreEigenvalueLaw ν N) ∧
      ∀ N, OV.Orbital.dixonAndersonKernel N (2 / 2) (by norm_num) ∘ₘ
        (μ (N + 1) : Measure (OV.Tuple (N + 1))) = (μ N : Measure (OV.Tuple N)) := by
  intro ν hν
  refine ⟨OV.Ensembles.inverseLaguerreRow 2 (by norm_num) ⟨ν, hν⟩,
    ReuseCheck.inverseLaguerreRow_measure_eq ν hν, ?_⟩
  exact OV.Ensembles.inverseLaguerre_consistent 2 (by norm_num) ⟨ν, hν⟩

end InverseWishartComparator
