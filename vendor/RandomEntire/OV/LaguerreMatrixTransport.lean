module

public import OV.LaguerreInverseWeights

/-! # Actual Laguerre and inverse-Laguerre matrix laws and their scaled inverse -/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace OV.Ensembles

open OV.MatrixModel

noncomputable def laguerreMatrixRaw (η : ℝ) (N : ℕ) : Measure (Hermitian N) :=
  (positiveHermitianLebesgue N).withDensity (fun A => ENNReal.ofReal (laguerreProduct η (eigenvalues A).x))

noncomputable def inverseLaguerreMatrixRaw (η : ℝ) (N : ℕ) : Measure (Hermitian N) :=
  (positiveHermitianLebesgue N).withDensity
    (fun A => ENNReal.ofReal (inverseLaguerreProduct η (eigenvalues A).x))

theorem inverseLaguerreMatrixRaw_eq (η : ℝ) (N : ℕ) :
    inverseLaguerreMatrixRaw η N = weightedHermitianMeasure (ilMatrixBody η N) := by
  have hp : Measurable (fun A : Hermitian N => positiveBody N (eigenvalues A)) :=
    (measurable_positiveBody N).comp (measurable_eigenvalues N)
  have hw : Measurable (fun A : Hermitian N => ENNReal.ofReal (inverseLaguerreProduct η (eigenvalues A).x)) :=
    ((measurable_inverseLaguerreProduct η N).comp (Tuple.measurable_x.comp (measurable_eigenvalues N))).ennreal_ofReal
  unfold inverseLaguerreMatrixRaw positiveHermitianLebesgue weightedHermitianMeasure
  rw [← withDensity_mul _ hp hw]
  apply withDensity_congr_ae
  apply Filter.Eventually.of_forall
  intro A
  simp only [Pi.mul_apply]
  by_cases hA : ∀ i, 0 < (eigenvalues A).x i <;>
    simp [positiveBody, positiveRawBody, ilMatrixBody, inverseLaguerreProduct, hA]

theorem inverseLaguerreMatrixRaw_mass (η : ILParameter) (N : ℕ) :
    FinitePositiveMass (inverseLaguerreMatrixRaw η.value N) := by
  rw [inverseLaguerreMatrixRaw_eq]
  exact weightedHermitianMeasure_finitePositiveMass _ (measurable_ilMatrixBody η.value N) (ilMatrixBody_mass η N)

/-- The unnormalized change of variables retains its exact scale constant. -/
theorem inverseLaguerreMatrixRaw_map_scaledInverse (η : ℝ) (N : ℕ) :
    (inverseLaguerreMatrixRaw η N).map scaledInverse =
      ENNReal.ofReal ((2 : ℝ)^(-(N : ℝ)*(η+(N : ℝ)))) • laguerreMatrixRaw η N := by
  have hw : Measurable (fun A : Hermitian N => ENNReal.ofReal (inverseLaguerreProduct η (eigenvalues A).x)) :=
    ((measurable_inverseLaguerreProduct η N).comp (Tuple.measurable_x.comp (measurable_eigenvalues N))).ennreal_ofReal
  change ((positiveHermitianLebesgue N).withDensity _).map scaledInverse = _
  rw [positiveHermitian_withDensity_map_scaledInverse N _ hw]
  unfold laguerreMatrixRaw
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  apply withDensity_congr_ae
  filter_upwards [positiveHermitianLebesgue_ae_positive N] with A hA
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [eigenvalues_scaledInverse A hA]
  change ENNReal.ofReal (inverseJacobian (eigenvalues A).x) *
      ENNReal.ofReal (inverseLaguerreProduct η (scaledReciprocalReverse (eigenvalues A).x)) = _
  rw [← ENNReal.ofReal_mul (inverseJacobian_pos _ hA).le,
    inverseLaguerreProduct_scaledReciprocal η _ hA,
    ENNReal.ofReal_mul (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le]

theorem laguerreMatrixRaw_mass (η : ILParameter) (N : ℕ) : FinitePositiveMass (laguerreMatrixRaw η.value N) := by
  have hmap := inverseLaguerreMatrixRaw_map_scaledInverse η.value N
  have hm : inverseLaguerreMatrixRaw η.value N univ =
      ENNReal.ofReal ((2 : ℝ)^(-(N : ℝ)*(η.value+(N : ℝ)))) * laguerreMatrixRaw η.value N univ := by
    have h := congrArg (fun μ : Measure (Hermitian N) => μ univ) hmap
    simpa only [Measure.map_apply (measurable_scaledInverse N) MeasurableSet.univ,
      preimage_univ, smul_apply, smul_eq_mul] using h
  have hc : ENNReal.ofReal ((2 : ℝ)^(-(N : ℝ)*(η.value+(N : ℝ)))) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)).ne'
  constructor
  · exact (ENNReal.mul_pos_iff.mp (hm ▸ (inverseLaguerreMatrixRaw_mass η N).positive)).2
  · exact ENNReal.lt_top_of_mul_ne_top_right (hm ▸ (inverseLaguerreMatrixRaw_mass η N).finite).ne hc

noncomputable def laguerreLebesgueLaw (η : ILParameter) (N : ℕ) : ProbabilityMeasure (Hermitian N) :=
  normalize (laguerreMatrixRaw η.value N) (laguerreMatrixRaw_mass η N)

theorem normalize_map_of_proportional {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (μ : Measure S) (ν : Measure T) (hμ : FinitePositiveMass μ) (hν : FinitePositiveMass ν)
    (f : S → T) (hf : Measurable f) (c : ℝ≥0∞) (he : μ.map f = c • ν) :
    (normalize μ hμ : Measure S).map f = (normalize ν hν : Measure T) := by
  have h := normalize_comp_of_proportional (Kernel.deterministic f hf) μ ν hμ hν c
    (by simpa only [Measure.deterministic_comp_eq_map] using he)
  simpa only [Measure.deterministic_comp_eq_map] using h

theorem inverseLaguerreLebesgueLaw_map_scaledInverse (η : ILParameter) (N : ℕ) :
    (inverseLaguerreLebesgueLaw η N : Measure (Hermitian N)).map scaledInverse =
      (laguerreLebesgueLaw η N : Measure (Hermitian N)) := by
  have h := normalize_map_of_proportional (inverseLaguerreMatrixRaw η.value N) (laguerreMatrixRaw η.value N)
    (inverseLaguerreMatrixRaw_mass η N) (laguerreMatrixRaw_mass η N) scaledInverse (measurable_scaledInverse N) _
    (inverseLaguerreMatrixRaw_map_scaledInverse η.value N)
  have hn : normalize (inverseLaguerreMatrixRaw η.value N) (inverseLaguerreMatrixRaw_mass η N) =
      inverseLaguerreLebesgueLaw η N := by
    unfold inverseLaguerreLebesgueLaw
    congr 1
    exact inverseLaguerreMatrixRaw_eq η.value N
  simpa only [hn, laguerreLebesgueLaw] using h

/-- The literal transformation in Section 3.2: H -> 2 H^-1 sends the
normalized Laguerre density to the normalized inverse-Laguerre density. -/
theorem laguerreLebesgueLaw_map_scaledInverse (η : ILParameter) (N : ℕ) :
    (laguerreLebesgueLaw η N : Measure (Hermitian N)).map scaledInverse =
      (inverseLaguerreLebesgueLaw η N : Measure (Hermitian N)) := by
  rw [← inverseLaguerreLebesgueLaw_map_scaledInverse η N,
    Measure.map_map (measurable_scaledInverse N) (measurable_scaledInverse N)]
  have hp : ∀ᵐ A ∂(inverseLaguerreLebesgueLaw η N : Measure (Hermitian N)), ∀ i, 0 < (eigenvalues A).x i := by
    change ∀ᵐ A ∂((_ : ℝ≥0∞) • weightedHermitianMeasure (ilMatrixBody η.value N)), _
    rw [← inverseLaguerreMatrixRaw_eq]
    apply Measure.ae_smul_measure _ _
    exact Measure.AbsolutelyContinuous.ae_le (withDensity_absolutelyContinuous (positiveHermitianLebesgue N) _)
      (positiveHermitianLebesgue_ae_positive N)
  calc
    _ = (inverseLaguerreLebesgueLaw η N : Measure (Hermitian N)).map id := by
      apply Measure.map_congr
      filter_upwards [hp] with A hA
      exact scaledInverse_involutive_of_det_ne_zero A (det_ne_zero_of_positive_eigenvalues A hA)
    _ = _ := Measure.map_id

end OV.Ensembles
