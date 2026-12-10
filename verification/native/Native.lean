import OV.LaguerreMatrixTransport
import OV.WeylConstant
import OV.EnsembleLebesgueLaws
import OV.MatrixCompressionLaws
import OV.PureBoundaryIdentification

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace InverseWishart.NativeReuseCheck

open OV.Ensembles OV.MatrixModel

example (ν : ℝ) (hν : -1 < ν) (N : ℕ) :
    (laguerreLebesgueLaw ⟨ν, hν⟩ N : Measure (Hermitian N)).map scaledInverse =
      (inverseLaguerreLebesgueLaw ⟨ν, hν⟩ N : Measure (Hermitian N)) :=
  laguerreLebesgueLaw_map_scaledInverse ⟨ν, hν⟩ N

example (N : ℕ) :
    weylConstant N = ENNReal.ofReal
      (Real.pi ^ (N * (N - 1) / 2) / (∏ k ∈ Finset.range N, (k.factorial : ℝ))) :=
  weylConstant_eq N

example (ν : ℝ) (hν : -1 < ν) (N : ℕ) :
    ((canonicalInverseLaguerreMatrixLaw ⟨ν, hν⟩ : ProbabilityMeasure InfiniteHermitian) :
      Measure InfiniteHermitian).map (corner N) =
      (inverseLaguerreLebesgueLaw ⟨ν, hν⟩ N : Measure (Hermitian N)) :=
  canonicalInverseLaguerreMatrixLaw_corner_density ⟨ν, hν⟩ N

#check hermitianLebesgue_map_eigenvalues
#check weylConstant_eq
#check invariant_coherentSpectralRows
#check matrixArrayEquiv
#check arrayDiagonal_cornerArray
#check pureBoundaryMatrixLaw_diagonal
#check infiniteMatrixLaw_unique
#check eigenvalues_scaledInverse
#check lintegral_scaledReciprocalReverse
#check positiveHermitian_withDensity_map_scaledInverse
#check inverseLaguerreMatrixRaw_map_scaledInverse
#check laguerreLebesgueLaw_map_scaledInverse
#check canonicalInverseLaguerreMatrixLaw_corner_density
#print axioms hermitianLebesgue_map_eigenvalues
#print axioms weylConstant_eq
#print axioms invariant_coherentSpectralRows
#print axioms matrixArrayEquiv
#print axioms arrayDiagonal_cornerArray
#print axioms lintegral_scaledReciprocalReverse
#print axioms laguerreLebesgueLaw_map_scaledInverse
#print axioms canonicalInverseLaguerreMatrixLaw_corner_density

end InverseWishart.NativeReuseCheck
