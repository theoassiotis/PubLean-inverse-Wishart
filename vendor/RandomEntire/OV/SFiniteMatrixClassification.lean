module

public import OV.WeylWeightedLaws

/-! # Unitary invariant sigma-finite measures are determined by their spectra -/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Set

namespace OV.MatrixModel

/-- The spectral marginal recovers an invariant finite matrix law by Haar mixing. -/
theorem invariant_sfinite_eq_spectral_mixture {N : ℕ} (μ : Measure (Hermitian N))
    [SFinite μ] (hμ : UnitarilyInvariant μ) :
    matrixOrbitalKernel N ∘ₘ (μ.map eigenvalues) = μ := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ hs) (measurable_eigenvalues N)]
  have hm : Measurable (fun p : Hermitian N × UnitaryMatrix N => conjugate p.2 p.1) :=
    ((continuous_conjugate N).comp continuous_swap).measurable
  have hpre := hm hs
  calc
    _ = ∫⁻ A, (unitaryHaar N) ((fun U => conjugate U A) ⁻¹' s) ∂μ := by
      apply lintegral_congr
      intro A
      rw [← haar_conjugate_eq_orbital A, Measure.map_apply _ hs]
      exact ((continuous_conjugate N).comp (continuous_id.prodMk continuous_const)).measurable
    _ = (μ.prod (unitaryHaar N)) ((fun p => conjugate p.2 p.1) ⁻¹' s) :=
      (Measure.prod_apply hpre).symm
    _ = ∫⁻ U, μ ((conjugate U) ⁻¹' s) ∂(unitaryHaar N) := Measure.prod_apply_symm hpre
    _ = ∫⁻ _ : UnitaryMatrix N, μ s ∂(unitaryHaar N) := by
      apply lintegral_congr
      intro U
      have hc : Measurable (conjugate U) :=
        ((continuous_conjugate N).comp (continuous_const.prodMk continuous_id)).measurable
      rw [← Measure.map_apply hc hs, hμ U]
    _ = μ s := by simp

/-- Repeated eigenvalues cause no exception to uniqueness. -/
theorem invariant_sfinite_eq_of_spectral_law_eq {N : ℕ} (μ ν : Measure (Hermitian N))
    [SFinite μ] [SFinite ν]
    (hμ : UnitarilyInvariant μ) (hν : UnitarilyInvariant ν)
    (h : μ.map eigenvalues = ν.map eigenvalues) : μ = ν := by
  rw [← invariant_sfinite_eq_spectral_mixture μ hμ, ← invariant_sfinite_eq_spectral_mixture ν hν, h]


end OV.MatrixModel
