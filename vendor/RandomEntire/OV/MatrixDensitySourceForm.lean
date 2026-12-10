module

public import OV.MatrixSpectralIdentities
public import OV.LaguerreMatrixTransport
public import OV.WeylConstant

/-! # Source determinant/trace formulas and harmless cone boundaries

For Hua–Pickrell the determinant powers use spectral logarithms: the product
of the scalar principal powers of 1 ± i lambda, as in the eigenvalue density.
This is needed for complex s; taking a principal power after multiplying all
eigenvalue factors can cross a branch cut.
-/

@[expose] public section

open Matrix MeasureTheory Set Finset
open scoped ENNReal ComplexOrder ComplexConjugate

namespace OV.MatrixModel

open OV.Orbital OV.Ensembles

theorem det_re_eq_prod_ordered {N : ℕ} (A : Hermitian N) :
    A.val.det.re = ∏ i, (eigenvalues A).x i := by
  rw [det_eq_prod_ordered_eigenvalues, ← Complex.ofReal_prod]
  rfl

theorem laguerreProduct_eq_det_trace {N : ℕ} (η : ℝ) (A : Hermitian N)
    (hA : ∀ i, 0 < (eigenvalues A).x i) :
    laguerreProduct η (eigenvalues A).x = A.val.det.re^η * Real.exp (-A.val.trace.re) := by
  rw [laguerreProduct, Finset.prod_mul_distrib,
    ← rpow_finset_prod _ _ (fun i _ => (hA i).le) η,
    ← Real.exp_sum, det_re_eq_prod_ordered, trace_re_eq_sum_ordered, Finset.sum_neg_distrib]

theorem inverseLaguerreProduct_eq_det_trace {N : ℕ} (η : ℝ) (A : Hermitian N)
    (hA : ∀ i, 0 < (eigenvalues A).x i) :
    inverseLaguerreProduct η (eigenvalues A).x =
      A.val.det.re^(-η - 2*(N : ℝ)) * Real.exp (-2 * A.val⁻¹.trace.re) := by
  rw [inverseLaguerreProduct, Finset.prod_mul_distrib,
    ← rpow_finset_prod _ _ (fun i _ => (hA i).le) (-η - 2*(N : ℝ)),
    ← Real.exp_sum, det_re_eq_prod_ordered, trace_inv_re_eq_sum_reciprocals A hA]
  congr 1
  congr 1
  simp only [div_eq_mul_inv, Finset.mul_sum]

theorem inverseJacobian_eq_det {N : ℕ} (A : Hermitian N) :
    inverseJacobian (eigenvalues A).x = (2 : ℝ)^(N*N) / A.val.det.re^(2*N) := by
  rw [inverseJacobian, det_re_eq_prod_ordered]

theorem hpMatrixBody_eq_complexPowers {N : ℕ} (s : ℂ) (A : Hermitian N) :
    ((hpMatrixBody s N (eigenvalues A)).toReal : ℂ) =
      ∏ i, (1 + Complex.I * ((eigenvalues A).x i : ℂ)) ^ (-s - (N : ℂ)) *
        (1 - Complex.I * ((eigenvalues A).x i : ℂ)) ^ (-conj s - (N : ℂ)) := by
  rw [hpMatrixBody, ENNReal.toReal_ofReal (Finset.prod_nonneg
    (fun i _ => (hpOneBody_pos 2 s N ((eigenvalues A).x i)).le)), Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [hpOneBody_eq_complexPowers, hpShift_two]
  norm_cast

/-- Zero eigenvalues have zero entry-Lebesgue measure. Hence replacing the
paper's nonnegative cone by the positive cone does not change its laws. -/
theorem hermitianLebesgue_ae_eigenvalues_ne_zero (N : ℕ) :
    ∀ᵐ A ∂hermitianLebesgue N, ∀ i, (eigenvalues A).x i ≠ 0 := by
  have hraw : ∀ᵐ x : Fin N → ℝ ∂volume, ∀ i, x i ≠ 0 :=
    ae_all_iff.mpr (fun i => Measure.ae_eval_ne (fun _ : Fin N => (volume : Measure ℝ)) i 0)
  have hp : ∀ᵐ x ∂(hermitianLebesgue N).map (fun A => (eigenvalues A).x), ∀ i, x i ≠ 0 := by
    rw [hermitianLebesgue_map_spectrum]
    apply Measure.ae_smul_measure _ _
    exact Measure.AbsolutelyContinuous.ae_le
      ((withDensity_absolutelyContinuous _ _).trans (Measure.restrict_le_self.absolutelyContinuous)) hraw
  exact (Measure.tendsto_ae_map
    (Tuple.measurable_x.comp (measurable_eigenvalues N)).aemeasurable).eventually hp

theorem posSemidef_iff_ordered_eigenvalues_nonneg {N : ℕ} (A : Hermitian N) :
    A.val.PosSemidef ↔ ∀ i, 0 ≤ (eigenvalues A).x i := by
  rw [A.property.posSemidef_iff_eigenvalues_nonneg]
  constructor
  · intro h i
    obtain ⟨j,hj⟩ := exists_library_eigenvalue A i
    rw [hj]
    exact h j
  · intro h j
    obtain ⟨i,hi⟩ := exists_ordered_eigenvalue A j
    rw [hi]
    exact h i

theorem hermitianLebesgue_ae_posSemidef_iff_posDef (N : ℕ) :
    ∀ᵐ A ∂hermitianLebesgue N, A.val.PosSemidef ↔ A.val.PosDef := by
  filter_upwards [hermitianLebesgue_ae_eigenvalues_ne_zero N] with A hA
  rw [posSemidef_iff_ordered_eigenvalues_nonneg, posDef_iff_ordered_eigenvalues_pos]
  exact forall_congr' (fun i => le_iff_lt_or_eq.trans (or_iff_left (Ne.symm (hA i))))

end OV.MatrixModel
