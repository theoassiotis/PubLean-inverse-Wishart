module

public import OV.HermitianInverseJacobian

/-! # Transport of arbitrary positive-Hermitian densities under the scaled inverse -/

@[expose] public section

open Matrix MeasureTheory Set Finset
open scoped ENNReal

namespace OV.MatrixModel

/-- The exact Jacobian identity acts on arbitrary matrix densities, not just
invariant densities or spectral test functions. -/
theorem positiveHermitian_withDensity_map_scaledInverse (N : ℕ)
    (w : Hermitian N → ℝ≥0∞) (hw : Measurable w) :
    ((positiveHermitianLebesgue N).withDensity w).map scaledInverse =
      (positiveHermitianLebesgue N).withDensity
        (fun A => ENNReal.ofReal (inverseJacobian (eigenvalues A).x) * w (scaledInverse A)) := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hT := measurable_scaledInverse N
  have hwT : Measurable (fun A : Hermitian N => w (scaledInverse A)) := hw.comp hT
  have hfT : Measurable (fun A : Hermitian N => f (scaledInverse A)) := hf.comp hT
  have hwTf : Measurable (fun A : Hermitian N => w (scaledInverse A) * f A) := hwT.mul hf
  have hJ : Measurable (fun A : Hermitian N => ENNReal.ofReal (inverseJacobian (eigenvalues A).x)) :=
    ((measurable_inverseJacobian N).comp (Tuple.measurable_x.comp (measurable_eigenvalues N))).ennreal_ofReal
  rw [lintegral_map hf hT, lintegral_withDensity_eq_lintegral_mul _ hw hfT]
  simp only [Pi.mul_apply]
  calc
    _ = ∫⁻ A, w (scaledInverse (scaledInverse A)) * f (scaledInverse A) ∂positiveHermitianLebesgue N := by
      apply lintegral_congr_ae
      filter_upwards [positiveHermitianLebesgue_ae_positive N] with A hA
      rw [scaledInverse_involutive_of_det_ne_zero A (det_ne_zero_of_positive_eigenvalues A hA)]
    _ = ∫⁻ A, w (scaledInverse A) * f A ∂(positiveHermitianLebesgue N).map scaledInverse :=
      (lintegral_map hwTf hT).symm
    _ = ∫⁻ A, ENNReal.ofReal (inverseJacobian (eigenvalues A).x) * (w (scaledInverse A) * f A)
        ∂positiveHermitianLebesgue N := by
      rw [positiveHermitianLebesgue_map_scaledInverse]
      change (∫⁻ A, w (scaledInverse A) * f A ∂(positiveHermitianLebesgue N).withDensity
        (fun A => ENNReal.ofReal (inverseJacobian (eigenvalues A).x))) = _
      rw [lintegral_withDensity_eq_lintegral_mul _ hJ hwTf]
      rfl
    _ = _ := by
      have hJwT : Measurable (fun A : Hermitian N =>
          ENNReal.ofReal (inverseJacobian (eigenvalues A).x) * w (scaledInverse A)) := hJ.mul hwT
      rw [lintegral_withDensity_eq_lintegral_mul _ hJwT hf]
      simp only [Pi.mul_apply, mul_assoc]

end OV.MatrixModel
