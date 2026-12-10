import InverseWishart
import OV.InverseLaguerreConsistency
import OV.HermitianSpectrum
import OV.MatrixClassification

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace InverseWishart.ReuseCheck

private theorem rawWeightAtTwo (ν : ℝ) {N : ℕ} (x : Fin N → ℝ)
    (hx : ∀ i, 0 < x i) :
    OV.Ensembles.ilRawWeight 2 ν x =
      vandermonde x ^ 2 * ∏ i, inverseLaguerreWeight ν N (x i) := by
  rw [OV.Ensembles.ilRawWeight, ite_eq_left hx]
  simp_rw [inverseLaguerreWeight, OV.Ensembles.ilExponent_two]
  unfold OV.Ensembles.vandermondePower vandermonde
  simp_rw [Real.rpow_two, sq_abs]
  rw [Finset.prod_pow]
  exact mul_comm _ _

theorem inverseLaguerreWeightAtTwo (ν : ℝ) {N : ℕ} (x : OV.Tuple N)
    (hx : ∀ i, 0 < x.x i) :
    OV.Ensembles.ilWeight 2 ν x =
      vandermonde x.x ^ 2 * ∏ i, inverseLaguerreWeight ν N (x.x i) :=
  (OV.Ensembles.ilRawWeight_tuple 2 ν x).symm.trans (rawWeightAtTwo ν x.x hx)

theorem inverseLaguerreRow_measure_eq (ν : ℝ) (hν : -1 < ν) (N : ℕ) :
    (OV.Ensembles.inverseLaguerreRow 2 (by norm_num) ⟨ν, hν⟩ N :
      Measure (OV.Tuple N)).map OV.Tuple.x = inverseLaguerreEigenvalueLaw ν N := by
  classical
  let positive : Set (Fin N → ℝ) := {x | ∀ i, 0 < x i}
  let density (x : Fin N → ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (vandermonde x ^ 2 * ∏ i, inverseLaguerreWeight ν N (x i))
  let raw := OV.Ensembles.ilUnnormalized 2 ν N
  let rawTarget := (volume.restrict (positiveChamber N)).withDensity density
  have hp : MeasurableSet positive := by
    simp only [positive, ofPred_forall]
    exact MeasurableSet.iInter (fun i => measurableSet_lt measurable_const (measurable_pi_apply i))
  have hw : (fun x => ENNReal.ofReal (OV.Ensembles.ilRawWeight 2 ν x)) =
      positive.indicator density := by
    funext x
    by_cases hx : x ∈ positive
    · rw [indicator_of_mem hx, rawWeightAtTwo ν x hx]
    · have hn : ¬ ∀ i, 0 < x i := hx
      rw [indicator_of_notMem hx, OV.Ensembles.ilRawWeight, ite_eq_right hn, ENNReal.ofReal_zero]
  have hChamber : positive ∩ {x | Antitone x} = positiveChamber N := by
    ext x
    exact and_comm
  have hRaw : raw.map OV.Tuple.x = rawTarget := by
    change (OV.Ensembles.ilUnnormalized 2 ν N).map OV.Tuple.x = rawTarget
    rw [OV.Ensembles.ilUnnormalized_map_x, hw, withDensity_indicator hp,
      Measure.restrict_restrict hp, hChamber]
  have hm : raw univ = rawTarget univ := by
    rw [← hRaw, Measure.map_apply OV.Tuple.measurable_x MeasurableSet.univ, preimage_univ]
  change ((raw univ)⁻¹ • raw).map OV.Tuple.x = normalize rawTarget
  rw [Measure.map_smul _ OV.Tuple.measurable_x.aemeasurable, hRaw, hm, normalize]

example (ν : ℝ) (hν : -1 < ν) :
    OV.Ensembles.InverseLaguerreConsistency 2 (by norm_num) ⟨ν, hν⟩ :=
  OV.Ensembles.inverseLaguerre_consistent 2 (by norm_num) ⟨ν, hν⟩

theorem spectrum_measurable (N : ℕ) :
    Measurable (fun A : Hermitian N => fun i => eigenvalues A i) := by
  exact OV.Tuple.measurable_x.comp (OV.MatrixModel.measurable_eigenvalues N)

#check OV.Ensembles.ilUnnormalized_mass
#check OV.Ensembles.inverseLaguerre_raw_comp
#check OV.Ensembles.inverseLaguerre_consistent
#check OV.Orbital.dixonAndersonKernel_density
#check OV.MatrixModel.invariant_eq_spectral_mixture
#print axioms inverseLaguerreWeightAtTwo
#print axioms inverseLaguerreRow_measure_eq
#print axioms spectrum_measurable
#print axioms OV.Ensembles.inverseLaguerre_consistent

end InverseWishart.ReuseCheck
