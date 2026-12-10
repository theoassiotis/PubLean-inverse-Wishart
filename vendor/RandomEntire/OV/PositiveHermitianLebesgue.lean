module

public import OV.ScaledInverseJacobianAlgebra
public import OV.SFiniteMatrixClassification

/-! # Positive Hermitian Lebesgue measure and its exact spectral integral -/

@[expose] public section

open Matrix MeasureTheory Set Finset
open scoped ENNReal

namespace OV.MatrixModel

open OV.Orbital

noncomputable def positiveRawBody (N : ℕ) (x : Fin N → ℝ) : ℝ≥0∞ :=
  if ∀ i, 0 < x i then 1 else 0

noncomputable def positiveBody (N : ℕ) (x : Tuple N) : ℝ≥0∞ := positiveRawBody N x.x

theorem measurableSet_positiveRaw (N : ℕ) : MeasurableSet {x : Fin N → ℝ | ∀ i, 0 < x i} := by
  simp only [ofPred_forall]
  exact MeasurableSet.iInter (fun i => measurableSet_lt measurable_const (measurable_pi_apply i))

theorem measurable_positiveRawBody (N : ℕ) : Measurable (positiveRawBody N) :=
  measurable_const.ite (measurableSet_positiveRaw N) measurable_const

theorem measurable_positiveBody (N : ℕ) : Measurable (positiveBody N) :=
  (measurable_positiveRawBody N).comp Tuple.measurable_x

noncomputable def positiveHermitianLebesgue (N : ℕ) : Measure (Hermitian N) :=
  weightedHermitianMeasure (positiveBody N)

theorem positiveHermitianLebesgue_eq_restrict (N : ℕ) :
    positiveHermitianLebesgue N = (hermitianLebesgue N).restrict
      {A | ∀ i, 0 < (eigenvalues A).x i} := by
  have hs : MeasurableSet {A : Hermitian N | ∀ i, 0 < (eigenvalues A).x i} :=
    (measurableSet_positiveRaw N).preimage (Tuple.measurable_x.comp (measurable_eigenvalues N))
  unfold positiveHermitianLebesgue weightedHermitianMeasure positiveBody positiveRawBody
  have he : (fun A : Hermitian N => if ∀ i, 0 < (eigenvalues A).x i then (1 : ℝ≥0∞) else 0) =
      ({A : Hermitian N | ∀ i, 0 < (eigenvalues A).x i}).indicator (fun _ => 1) := by
    funext A
    simp [Set.indicator]
  rw [he, withDensity_indicator hs, withDensity_const, one_smul]

instance positiveHermitianLebesgue_sigmaFinite (N : ℕ) : SigmaFinite (positiveHermitianLebesgue N) := by
  rw [positiveHermitianLebesgue_eq_restrict]
  infer_instance

theorem positiveHermitianLebesgue_invariant (N : ℕ) : UnitarilyInvariant (positiveHermitianLebesgue N) :=
  weightedHermitianMeasure_invariant _ (measurable_positiveBody N)

theorem lintegral_positiveHermitian_spectrum (N : ℕ)
    (f : (Fin N → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ A, f (eigenvalues A).x ∂positiveHermitianLebesgue N =
      weylConstant N * ∫⁻ x in positiveStrictChamber N, vandermondeNN x ^ 2 * f x := by
  have hspec : Measurable (fun A : Hermitian N => (eigenvalues A).x) :=
    Tuple.measurable_x.comp (measurable_eigenvalues N)
  have hpA : Measurable (fun A : Hermitian N => positiveRawBody N (eigenvalues A).x) :=
    (measurable_positiveRawBody N).comp hspec
  have hfA : Measurable (fun A : Hermitian N => f (eigenvalues A).x) := hf.comp hspec
  change (∫⁻ A, f (eigenvalues A).x ∂(hermitianLebesgue N).withDensity
    (fun A => positiveRawBody N (eigenvalues A).x)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hpA hfA]
  simp only [Pi.mul_apply]
  have hpF : Measurable (fun x : Fin N → ℝ => positiveRawBody N x * f x) :=
    (measurable_positiveRawBody N).mul hf
  rw [← lintegral_map hpF hspec, hermitianLebesgue_map_spectrum, lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul _ ((measurable_vandermondeNN N).pow_const 2) hpF]
  simp only [Pi.mul_apply, smul_eq_mul]
  congr 1
  rw [← lintegral_indicator (measurableSet_strictAnti N),
    ← lintegral_indicator (isOpen_positiveStrictChamber N).measurableSet]
  apply lintegral_congr
  intro x
  by_cases hs : StrictAnti x
  · rw [Set.indicator_of_mem hs]
    by_cases hp : ∀ i, 0 < x i
    · rw [Set.indicator_of_mem (show x ∈ positiveStrictChamber N from ⟨hs,hp⟩)]
      simp [positiveRawBody, hp]
    · rw [Set.indicator_of_notMem (show x ∉ positiveStrictChamber N from fun h => hp h.2)]
      simp [positiveRawBody, hp]
  · rw [Set.indicator_of_notMem hs,
      Set.indicator_of_notMem (show x ∉ positiveStrictChamber N from fun h => hs h.1)]

theorem positiveHermitianLebesgue_ae_positive (N : ℕ) :
    ∀ᵐ A ∂positiveHermitianLebesgue N, ∀ i, 0 < (eigenvalues A).x i := by
  rw [positiveHermitianLebesgue_eq_restrict]
  exact ae_restrict_mem ((measurableSet_positiveRaw N).preimage
    (Tuple.measurable_x.comp (measurable_eigenvalues N)))

end OV.MatrixModel
