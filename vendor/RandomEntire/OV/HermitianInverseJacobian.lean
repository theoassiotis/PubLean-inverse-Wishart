module

public import OV.PositiveHermitianLebesgue

/-! # Change of measure for H -> 2 H^-1 in real Hermitian entry coordinates

The proof uses the exact Weyl formula, the positive-chamber reciprocal
Jacobian and Haar averaging. Thus the change of variables holds for every
Borel matrix test, without selecting eigenvectors or imposing simple spectrum.
-/

@[expose] public section

open Matrix MeasureTheory Set Finset
open scoped ENNReal

namespace OV.MatrixModel

open OV.Orbital

theorem measurable_scaledReciprocalReverse (N : ℕ) : Measurable (@scaledReciprocalReverse N) := by
  unfold scaledReciprocalReverse
  fun_prop

theorem measurable_inverseJacobian (N : ℕ) : Measurable (@inverseJacobian N) := by
  unfold inverseJacobian
  fun_prop

theorem lintegral_positive_scaledInverse_spectrum (N : ℕ)
    (f : (Fin N → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ A, f (eigenvalues (scaledInverse A)).x ∂positiveHermitianLebesgue N =
      weylConstant N * ∫⁻ x in positiveStrictChamber N,
        vandermondeNN x ^ 2 * f (scaledReciprocalReverse x) := by
  calc
    _ = ∫⁻ A, f (scaledReciprocalReverse (eigenvalues A).x) ∂positiveHermitianLebesgue N := by
      apply lintegral_congr_ae
      filter_upwards [positiveHermitianLebesgue_ae_positive N] with A hA
      rw [eigenvalues_scaledInverse A hA]
      rfl
    _ = _ := lintegral_positiveHermitian_spectrum N _ (hf.comp (measurable_scaledReciprocalReverse N))

theorem inverseJacobian_weyl_ennreal {N : ℕ} (x : Fin N → ℝ) (hx : ∀ i, 0 < x i) :
    ENNReal.ofReal ((2 : ℝ)^N * ∏ i, ((x i)^2)⁻¹) * vandermondeNN (scaledReciprocalReverse x)^2 =
      ENNReal.ofReal (inverseJacobian x) * vandermondeNN x^2 := by
  unfold vandermondeNN
  rw [← ENNReal.ofReal_pow (abs_nonneg _) 2, ← ENNReal.ofReal_pow (abs_nonneg _) 2,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (inverseJacobian_pos x hx).le]
  congr 1
  rw [mul_comm]
  exact inverseJacobian_weyl x hx

theorem lintegral_positive_inverseJacobian (N : ℕ) (f : (Fin N → ℝ) → ℝ≥0∞) :
    ∫⁻ x in positiveStrictChamber N, vandermondeNN x^2 * f (scaledReciprocalReverse x) =
      ∫⁻ x in positiveStrictChamber N,
        ENNReal.ofReal (inverseJacobian x) * (vandermondeNN x^2 * f x) := by
  rw [lintegral_scaledReciprocalReverse N]
  apply setLIntegral_congr_fun (isOpen_positiveStrictChamber N).measurableSet
  intro x hx
  dsimp only
  rw [scaledReciprocalReverse_involutive, ← mul_assoc, inverseJacobian_weyl_ennreal x hx.2, mul_assoc]

noncomputable def inverseJacobianHermitianMeasure (N : ℕ) : Measure (Hermitian N) :=
  (positiveHermitianLebesgue N).withDensity (fun A => ENNReal.ofReal (inverseJacobian (eigenvalues A).x))

instance inverseJacobianHermitianMeasure_sfinite (N : ℕ) : SFinite (inverseJacobianHermitianMeasure N) := by
  unfold inverseJacobianHermitianMeasure
  infer_instance

theorem inverseJacobianHermitianMeasure_eq_weighted (N : ℕ) :
    inverseJacobianHermitianMeasure N = weightedHermitianMeasure
      (fun x => positiveBody N x * ENNReal.ofReal (inverseJacobian x.x)) := by
  unfold inverseJacobianHermitianMeasure positiveHermitianLebesgue weightedHermitianMeasure
  have hp : Measurable (fun A : Hermitian N => positiveBody N (eigenvalues A)) :=
    (measurable_positiveBody N).comp (measurable_eigenvalues N)
  have hJ : Measurable (fun A : Hermitian N => ENNReal.ofReal (inverseJacobian (eigenvalues A).x)) :=
    ((measurable_inverseJacobian N).comp (Tuple.measurable_x.comp (measurable_eigenvalues N))).ennreal_ofReal
  rw [← withDensity_mul _ hp hJ]
  rfl

theorem inverseJacobianHermitianMeasure_invariant (N : ℕ) :
    UnitarilyInvariant (inverseJacobianHermitianMeasure N) := by
  rw [inverseJacobianHermitianMeasure_eq_weighted]
  exact weightedHermitianMeasure_invariant _ ((measurable_positiveBody N).mul
    (((measurable_inverseJacobian N).comp Tuple.measurable_x).ennreal_ofReal))

theorem scaledInverse_positiveLebesgue_invariant (N : ℕ) :
    UnitarilyInvariant ((positiveHermitianLebesgue N).map scaledInverse) := by
  intro U
  have hU : Measurable (conjugate U) := (conjugationMeasurableEquiv U).measurable
  have hT := measurable_scaledInverse N
  rw [Measure.map_map hU hT]
  have he : conjugate U ∘ scaledInverse = scaledInverse ∘ conjugate U := by
    funext A
    exact (scaledInverse_conjugate U A).symm
  rw [he, ← Measure.map_map hT hU, positiveHermitianLebesgue_invariant N U]

/-- Exact matrix Jacobian as a change-of-measure identity: in the fixed N^2
real entry coordinates its density is 2^(N^2) det(H)^(-2N). -/
theorem positiveHermitianLebesgue_map_scaledInverse (N : ℕ) :
    (positiveHermitianLebesgue N).map scaledInverse = inverseJacobianHermitianMeasure N := by
  apply invariant_sfinite_eq_of_spectral_law_eq
  · exact scaledInverse_positiveLebesgue_invariant N
  · exact inverseJacobianHermitianMeasure_invariant N
  · apply (Tuple.isClosedEmbedding_x N).measurableEmbedding.map_injective
    apply Measure.ext_of_lintegral
    intro f hf
    have hspec : Measurable (fun A : Hermitian N => (eigenvalues A).x) :=
      Tuple.measurable_x.comp (measurable_eigenvalues N)
    rw [Measure.map_map Tuple.measurable_x (measurable_eigenvalues N),
      Measure.map_map Tuple.measurable_x (measurable_eigenvalues N)]
    simp only [Function.comp_def]
    have hfA : Measurable (fun A : Hermitian N => f (eigenvalues A).x) := hf.comp hspec
    rw [lintegral_map hf hspec, lintegral_map hfA (measurable_scaledInverse N), lintegral_map hf hspec]
    change (∫⁻ A, f (eigenvalues (scaledInverse A)).x ∂positiveHermitianLebesgue N) =
      ∫⁻ A, f (eigenvalues A).x ∂(positiveHermitianLebesgue N).withDensity
        (fun A => ENNReal.ofReal (inverseJacobian (eigenvalues A).x))
    have hJ : Measurable (fun A : Hermitian N => ENNReal.ofReal (inverseJacobian (eigenvalues A).x)) :=
      ((measurable_inverseJacobian N).comp hspec).ennreal_ofReal
    rw [lintegral_withDensity_eq_lintegral_mul _ hJ hfA]
    simp only [Pi.mul_apply]
    have hJf : Measurable (fun x : Fin N → ℝ => ENNReal.ofReal (inverseJacobian x) * f x) :=
      (measurable_inverseJacobian N).ennreal_ofReal.mul hf
    rw [lintegral_positive_scaledInverse_spectrum N f hf,
      lintegral_positiveHermitian_spectrum N _ hJf, lintegral_positive_inverseJacobian]
    congr 1
    apply lintegral_congr
    intro x
    ring

end OV.MatrixModel
