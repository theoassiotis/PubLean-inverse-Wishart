import NativeBoundary
import OrbitalBetaRandomEntire.PureDiagonalExport

open MeasureTheory

namespace InverseWishart.NativeReuseCheck

noncomputable def boundaryAtOne : OV.Orbital.BoundaryTheorems 1 zero_lt_one :=
  OrbitalBetaRandomEntire.nativeBoundaryTheorems ⟨1, zero_lt_one⟩

theorem pureDiagonalAtOne : OV.Orbital.PureDiagonalTheorem boundaryAtOne :=
  OrbitalBetaRandomEntire.nativePureDiagonalTheorem

theorem nativeInvariant_iff (μ : Measure InfiniteHermitian) [IsProbabilityMeasure μ] :
    OV.MatrixModel.InfiniteInvariant μ ↔ UnitarilyInvariant μ := by
  rw [OV.MatrixModel.infiniteInvariant_iff_finiteBlockInvariant]
  constructor
  · intro h N U
    rw [← infiniteConjugate_star_eq U]
    exact h N (star U)
  · intro h N U
    have he := infiniteConjugate_star_eq (star U)
    rw [star_star] at he
    rw [he]
    exact h N (star U)

/-- The generic orbital classification supplies the actual inverse Wishart recovery law. -/
theorem inverseWishartRecovery (ν : ℝ) (hν : -1 < ν)
    (M : ProbabilityMeasure InfiniteHermitian) (hM : IsInverseWishart ν M) :
    ∃ (hI : OV.MatrixModel.InfiniteInvariant (M : Measure InfiniteHermitian))
      (r : InfiniteHermitian → Omega), Measurable r ∧
      (∀ᵐ A ∂(M : Measure InfiniteHermitian), Recovers A (r A)) ∧
      M.map r = (OV.MatrixModel.matrixBoundaryLaw boundaryAtOne M hI).map parametersEquiv := by
  have hI := (nativeInvariant_iff _).mpr (inverseWishart_invariant ν hν M hM)
  exact ⟨hI, nativeBoundaryRecovery boundaryAtOne M hI⟩

#print axioms boundaryAtOne
#print axioms pureDiagonalAtOne
#print axioms inverseWishartRecovery

end InverseWishart.NativeReuseCheck
