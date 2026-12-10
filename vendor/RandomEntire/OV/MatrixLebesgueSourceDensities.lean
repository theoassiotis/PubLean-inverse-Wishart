module

public import OV.MatrixDensitySourceForm

/-! # Literal nonnegative-cone determinant/trace Lebesgue densities of Section 3.2 -/

@[expose] public section

open Matrix MeasureTheory Set Finset
open scoped ENNReal ComplexOrder

namespace OV.Ensembles

open OV.MatrixModel

noncomputable def laguerreMatrixDensity (η : ℝ) {N : ℕ} (A : Hermitian N) : ℝ≥0∞ :=
  by classical exact if A.val.PosSemidef then ENNReal.ofReal (A.val.det.re^η * Real.exp (-A.val.trace.re)) else 0

noncomputable def inverseLaguerreMatrixDensity (η : ℝ) {N : ℕ} (A : Hermitian N) : ℝ≥0∞ :=
  by classical exact if A.val.PosSemidef then
    ENNReal.ofReal (A.val.det.re^(-η - 2*(N : ℝ)) * Real.exp (-2 * A.val⁻¹.trace.re)) else 0

theorem laguerreMatrixRaw_eq_density (η : ℝ) (N : ℕ) :
    laguerreMatrixRaw η N = (hermitianLebesgue N).withDensity (laguerreMatrixDensity η) := by
  have hp : Measurable (fun A : Hermitian N => positiveBody N (eigenvalues A)) :=
    (measurable_positiveBody N).comp (measurable_eigenvalues N)
  have hw : Measurable (fun A : Hermitian N => ENNReal.ofReal (laguerreProduct η (eigenvalues A).x)) :=
    ((measurable_laguerreProduct η N).comp (Tuple.measurable_x.comp (measurable_eigenvalues N))).ennreal_ofReal
  unfold laguerreMatrixRaw positiveHermitianLebesgue weightedHermitianMeasure
  rw [← withDensity_mul _ hp hw]
  apply withDensity_congr_ae
  filter_upwards [hermitianLebesgue_ae_posSemidef_iff_posDef N] with A hA
  by_cases hpos : ∀ i, 0 < (eigenvalues A).x i
  · have hpsd : A.val.PosSemidef := hA.mpr ((posDef_iff_ordered_eigenvalues_pos A).mpr hpos)
    simp only [Pi.mul_apply, positiveBody, positiveRawBody, ite_eq_left hpos, one_mul,
      laguerreMatrixDensity, ite_eq_left hpsd]
    rw [laguerreProduct_eq_det_trace η A hpos]
  · have hpsd : ¬ A.val.PosSemidef := fun h => hpos ((posDef_iff_ordered_eigenvalues_pos A).mp (hA.mp h))
    simp [Pi.mul_apply, positiveBody, positiveRawBody, laguerreMatrixDensity, hpos, hpsd]

theorem inverseLaguerreMatrixRaw_eq_density (η : ℝ) (N : ℕ) :
    inverseLaguerreMatrixRaw η N = (hermitianLebesgue N).withDensity (inverseLaguerreMatrixDensity η) := by
  have hp : Measurable (fun A : Hermitian N => positiveBody N (eigenvalues A)) :=
    (measurable_positiveBody N).comp (measurable_eigenvalues N)
  have hw : Measurable (fun A : Hermitian N => ENNReal.ofReal (inverseLaguerreProduct η (eigenvalues A).x)) :=
    ((measurable_inverseLaguerreProduct η N).comp (Tuple.measurable_x.comp (measurable_eigenvalues N))).ennreal_ofReal
  unfold inverseLaguerreMatrixRaw positiveHermitianLebesgue weightedHermitianMeasure
  rw [← withDensity_mul _ hp hw]
  apply withDensity_congr_ae
  filter_upwards [hermitianLebesgue_ae_posSemidef_iff_posDef N] with A hA
  by_cases hpos : ∀ i, 0 < (eigenvalues A).x i
  · have hpsd : A.val.PosSemidef := hA.mpr ((posDef_iff_ordered_eigenvalues_pos A).mpr hpos)
    simp only [Pi.mul_apply, positiveBody, positiveRawBody, ite_eq_left hpos, one_mul,
      inverseLaguerreMatrixDensity, ite_eq_left hpsd]
    rw [inverseLaguerreProduct_eq_det_trace η A hpos]
  · have hpsd : ¬ A.val.PosSemidef := fun h => hpos ((posDef_iff_ordered_eigenvalues_pos A).mp (hA.mp h))
    simp [Pi.mul_apply, positiveBody, positiveRawBody, inverseLaguerreMatrixDensity, hpos, hpsd]

theorem laguerreLebesgueLaw_density (η : ILParameter) (N : ℕ) :
    ∃ Z : ℝ≥0∞, 0 < Z ∧ Z < ∞ ∧
      (laguerreLebesgueLaw η N : Measure (Hermitian N)) =
        Z⁻¹ • (hermitianLebesgue N).withDensity (laguerreMatrixDensity η.value) := by
  refine ⟨laguerreMatrixRaw η.value N univ, (laguerreMatrixRaw_mass η N).positive,
    (laguerreMatrixRaw_mass η N).finite, ?_⟩
  change (laguerreMatrixRaw η.value N univ)⁻¹ • laguerreMatrixRaw η.value N = _
  rw [laguerreMatrixRaw_eq_density]

theorem inverseLaguerreLebesgueLaw_density (η : ILParameter) (N : ℕ) :
    ∃ Z : ℝ≥0∞, 0 < Z ∧ Z < ∞ ∧
      (inverseLaguerreLebesgueLaw η N : Measure (Hermitian N)) =
        Z⁻¹ • (hermitianLebesgue N).withDensity (inverseLaguerreMatrixDensity η.value) := by
  refine ⟨inverseLaguerreMatrixRaw η.value N univ, (inverseLaguerreMatrixRaw_mass η N).positive,
    (inverseLaguerreMatrixRaw_mass η N).finite, ?_⟩
  change (weightedHermitianMeasure (ilMatrixBody η.value N) univ)⁻¹ •
    weightedHermitianMeasure (ilMatrixBody η.value N) = _
  rw [← inverseLaguerreMatrixRaw_eq, inverseLaguerreMatrixRaw_eq_density]


/-- The actual infinite Hua–Pickrell law has the Section 3.2 entry-Lebesgue
marginals. Complex powers are identified by `hpMatrixBody_eq_complexPowers`. -/
theorem canonicalHuaPickrellMatrixLaw_corner_lebesgue (s : HPParameter) (N : ℕ) :
    ∃ Z : ℝ≥0∞, 0 < Z ∧ Z < ∞ ∧
      (canonicalHuaPickrellMatrixLaw s : Measure InfiniteHermitian).map (corner N) =
        Z⁻¹ • (hermitianLebesgue N).withDensity (fun A => hpMatrixBody s.value N (eigenvalues A)) := by
  have hm := weightedHermitianMeasure_finitePositiveMass _ (measurable_hpMatrixBody s.value N) (hpMatrixBody_mass s N)
  refine ⟨weightedHermitianMeasure (hpMatrixBody s.value N) univ, hm.positive, hm.finite, ?_⟩
  rw [canonicalHuaPickrellMatrixLaw_corner_density]
  rfl

/-- The actual infinite inverse-Laguerre law has the literal determinant /
trace density on the source's nonnegative cone, with eta > -1. -/
theorem canonicalInverseLaguerreMatrixLaw_corner_lebesgue (η : ILParameter) (N : ℕ) :
    ∃ Z : ℝ≥0∞, 0 < Z ∧ Z < ∞ ∧
      (canonicalInverseLaguerreMatrixLaw η : Measure InfiniteHermitian).map (corner N) =
        Z⁻¹ • (hermitianLebesgue N).withDensity (inverseLaguerreMatrixDensity η.value) := by
  rw [canonicalInverseLaguerreMatrixLaw_corner_density]
  exact inverseLaguerreLebesgueLaw_density η N

end OV.Ensembles
