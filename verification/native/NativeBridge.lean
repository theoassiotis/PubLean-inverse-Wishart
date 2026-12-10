import InverseWishart.MatrixWeyl
import InverseWishart.Statements
import OV.WeylConstant
import OV.EnsembleLebesgueLaws
import OV.MatrixLebesgueSourceDensities

open MeasureTheory Set
open scoped ENNReal ComplexOrder

namespace InverseWishart.NativeReuseCheck

private theorem hermitianLebesgue_eq (N : ℕ) :
    InverseWishart.hermitianLebesgue N = OV.MatrixModel.hermitianLebesgue N := rfl

private theorem eigenvalues_eq (N : ℕ) :
    @InverseWishart.eigenvalues N = fun A => (OV.MatrixModel.eigenvalues A).x := rfl

/-- The receiving project's Weyl formula, with the same independent-entry reference measure. -/
theorem finiteWeylFormula : InverseWishart.FiniteWeylFormula := by
  intro N
  have he : Measurable (@InverseWishart.eigenvalues N) :=
    (OV.Tuple.measurable_x.comp (OV.MatrixModel.measurable_eigenvalues N))
  refine ⟨he, OV.MatrixModel.weylConstant N, (OV.MatrixModel.weylConstant_pos N).ne',
    OV.MatrixModel.weylConstant_ne_top N, ?_⟩
  apply Measure.ext_of_lintegral
  intro g hg
  have hv : Measurable (fun (x : Fin N → ℝ) => ENNReal.ofReal (InverseWishart.vandermonde x ^ 2)) := by
    apply Measurable.ennreal_ofReal
    unfold InverseWishart.vandermonde
    fun_prop
  rw [lintegral_map hg he, lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ hv hg,
    hermitianLebesgue_eq, eigenvalues_eq,
    OV.MatrixModel.lintegral_hermitianLebesgue_spectrum N g hg,
    OV.MatrixModel.lintegral_vandermonde_strict_eq_closed]
  congr 1
  apply lintegral_congr
  intro x
  simp only [Pi.mul_apply]
  unfold OV.Orbital.vandermondeNN
  rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, InverseWishart.matrix_det_vandermonde_sq]

theorem finiteEigenvalueIdentification : InverseWishart.Draft.FiniteEigenvalueIdentification :=
  InverseWishart.finiteEigenvalueIdentification_of_weyl finiteWeylFormula

/-- The normalized matrix law uses the trace and determinant weight of equation (1.3). -/
theorem inverseLaguerreLebesgueLaw_eq (ν : ℝ) (hν : -1 < ν) (N : ℕ) :
    (OV.Ensembles.inverseLaguerreLebesgueLaw ⟨ν, hν⟩ N :
      Measure (InverseWishart.Hermitian N)) = InverseWishart.finiteInverseWishart ν N := by
  unfold OV.Ensembles.inverseLaguerreLebesgueLaw OV.Ensembles.normalize
    OV.MatrixModel.weightedHermitianMeasure InverseWishart.finiteInverseWishart
  change InverseWishart.normalize
    ((OV.MatrixModel.hermitianLebesgue N).withDensity
      (fun A => OV.Ensembles.ilMatrixBody ν N (OV.MatrixModel.eigenvalues A))) = _
  rw [← hermitianLebesgue_eq]
  congr 2
  funext A
  rw [InverseWishart.inverseWishartWeight_eq_spectralWeight,
    InverseWishart.inverseWishartSpectralWeight, OV.Ensembles.ilMatrixBody]
  have he : (OV.MatrixModel.eigenvalues A).x = InverseWishart.eigenvalues A :=
    (congrFun (eigenvalues_eq N) A).symm
  rw [he]
  by_cases h : ∀ i, 0 < InverseWishart.eigenvalues A i
  · rw [ite_eq_left h, ite_eq_left h]
    rfl
  · rw [ite_eq_right h, ite_eq_right h, ENNReal.ofReal_zero]

/-- Section 1.3's finite Wishart density uses the same entry measure and
agrees with the pinned ordinary Laguerre matrix law. -/
theorem laguerreLebesgueLaw_eq (ν : ℝ) (hν : -1 < ν) (N : ℕ) :
    (OV.Ensembles.laguerreLebesgueLaw ⟨ν, hν⟩ N : Measure (Hermitian N)) =
      finiteWishart ν N := by
  classical
  change normalize (OV.Ensembles.laguerreMatrixRaw ν N) = normalize _
  rw [OV.Ensembles.laguerreMatrixRaw_eq_density, ← hermitianLebesgue_eq]
  congr 1
  apply withDensity_congr_ae
  rw [hermitianLebesgue_eq]
  filter_upwards [OV.MatrixModel.hermitianLebesgue_ae_posSemidef_iff_posDef N] with A hA
  have hpos : A.val.PosSemidef ↔ A ∈ positiveHermitian N :=
    hA.trans (OV.MatrixModel.posDef_iff_ordered_eigenvalues_pos A)
  by_cases h : A ∈ positiveHermitian N
  · rw [OV.Ensembles.laguerreMatrixDensity, wishartWeight, ite_eq_left (hpos.mpr h), ite_eq_left h]
    rfl
  · rw [OV.Ensembles.laguerreMatrixDensity, wishartWeight, ite_eq_right (mt hpos.mp h),
      ite_eq_right h, ENNReal.ofReal_zero]

/-- The normalized matrix-level change of variables Y = 2 X⁻¹ in Section 1.3. -/
theorem finiteWishart_map_scaledInverse (ν : ℝ) (hν : -1 < ν) (N : ℕ) :
    (finiteWishart ν N).map OV.MatrixModel.scaledInverse = finiteInverseWishart ν N := by
  rw [← laguerreLebesgueLaw_eq ν hν N, ← inverseLaguerreLebesgueLaw_eq ν hν N]
  exact OV.Ensembles.laguerreLebesgueLaw_map_scaledInverse ⟨ν, hν⟩ N

theorem inverseWishartExistence : InverseWishart.Draft.InverseWishartExistence := by
  intro ν hν
  let η : OV.Ensembles.ILParameter := ⟨ν, hν⟩
  let M := OV.Ensembles.canonicalInverseLaguerreMatrixLaw η
  have hM : InverseWishart.IsInverseWishart ν M := by
    intro N
    change (M : Measure InverseWishart.InfiniteHermitian).map (OV.MatrixModel.corner (N + 1)) = _
    rw [OV.Ensembles.canonicalInverseLaguerreMatrixLaw_corner_density]
    exact inverseLaguerreLebesgueLaw_eq ν hν _
  refine ⟨M, hM, fun P hP => ?_⟩
  apply ProbabilityMeasure.toMeasure_injective
  apply OV.MatrixModel.eq_of_corner_laws_eq
  intro N
  cases N with
  | zero =>
    have he : OV.MatrixModel.corner 0 = fun _ => OV.MatrixModel.corner 0 (⟨0, Matrix.isHermitian_zero⟩ :
        InverseWishart.InfiniteHermitian) := by
      funext A
      apply Subtype.ext
      ext i
      exact Fin.elim0 i
    rw [he, Measure.map_const, Measure.map_const, measure_univ, measure_univ]
  | succ N =>
    change (P : Measure InverseWishart.InfiniteHermitian).map (InverseWishart.corner (N + 1)) =
      (M : Measure InverseWishart.InfiniteHermitian).map (InverseWishart.corner (N + 1))
    rw [hP N, hM N]

theorem matrixCornerConsistency : InverseWishart.Draft.MatrixCornerConsistency := by
  intro ν hν N hN
  obtain ⟨P, hP, _⟩ := inverseWishartExistence ν hν
  cases N with
  | zero => omega
  | succ n =>
    have hm : Measurable (InverseWishart.restrictCorner (Nat.le_succ (n + 1))) :=
      (OV.MatrixModel.continuous_restrict _).measurable
    rw [← hP (n + 1), ← hP n, Measure.map_map hm (InverseWishart.continuous_corner _).measurable]
    rfl

private theorem extendUnitary_eq_blockMatrix {N K : ℕ} (h : N ≤ K)
    (U : InverseWishart.UnitaryMatrix N) :
    (OV.MatrixModel.extendUnitaryTo h U : Matrix (Fin K) (Fin K) ℂ) =
      InverseWishart.blockMatrix U K := by
  induction K, h using Nat.le_induction with
  | base =>
    rw [OV.MatrixModel.extendUnitaryTo_self]
    ext i j
    simp [InverseWishart.blockMatrix]
  | succ K h ih =>
    rw [OV.MatrixModel.extendUnitaryTo_succ h]
    ext i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;>
      refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [InverseWishart.blockMatrix, Nat.not_lt_of_ge h]
    · simp [InverseWishart.blockMatrix, Nat.not_lt_of_ge h, Ne.symm (Fin.castSucc_ne_last j)]
    · simp [InverseWishart.blockMatrix, Nat.not_lt_of_ge h]
    · rw [OV.MatrixModel.extendUnitary_castSucc, ih]
      simp [InverseWishart.blockMatrix]

private theorem blockMatrix_star {N : ℕ} (U : InverseWishart.UnitaryMatrix N) (K : ℕ) :
    InverseWishart.blockMatrix (star U) K = star (InverseWishart.blockMatrix U K) := by
  ext i j
  simp only [InverseWishart.blockMatrix, Matrix.of_apply, Matrix.star_apply]
  by_cases hi : i.val < N <;> by_cases hj : j.val < N
  · simp [hi, hj, Matrix.star_apply]
  · have hne : j ≠ i := fun h => hj (h.symm ▸ hi)
    simp [hi, hj, hne]
  · have hne : i ≠ j := fun h => hi (h.symm ▸ hj)
    simp [hi, hj, hne]
  · by_cases he : i = j
    · simp [he, hj]
    · simp [hi, hj, he, Ne.symm he]

theorem infiniteConjugate_star_eq {N : ℕ} (U : InverseWishart.UnitaryMatrix N) :
    OV.MatrixModel.infiniteConjugate (star U) = InverseWishart.conjugate U := by
  funext A
  apply Subtype.ext
  ext i j
  let K := max N (max i j + 1)
  let a : Fin K := ⟨i, by dsimp [K]; omega⟩
  let b : Fin K := ⟨j, by dsimp [K]; omega⟩
  have hK : N ≤ K := le_max_left ..
  have he := congrArg (fun C : InverseWishart.Hermitian K => C.val a b)
    (OV.MatrixModel.corner_infiniteConjugate_of_ge (star U) A hK)
  change _ = (((OV.MatrixModel.extendUnitaryTo hK (star U) : Matrix (Fin K) (Fin K) ℂ) *
    (InverseWishart.corner K A).val *
      star (OV.MatrixModel.extendUnitaryTo hK (star U) : Matrix (Fin K) (Fin K) ℂ)) a b) at he
  rw [extendUnitary_eq_blockMatrix, blockMatrix_star, star_star] at he
  exact he

/-- The inverse Wishart law is invariant under X ↦ diag(U,I)† X diag(U,I). -/
theorem inverseWishart_invariant (ν : ℝ) (hν : -1 < ν)
    (M : ProbabilityMeasure InverseWishart.InfiniteHermitian)
    (hM : InverseWishart.IsInverseWishart ν M) :
    InverseWishart.UnitarilyInvariant (M : Measure InverseWishart.InfiniteHermitian) := by
  let η : OV.Ensembles.ILParameter := ⟨ν, hν⟩
  let P := OV.Ensembles.canonicalInverseLaguerreMatrixLaw η
  obtain ⟨Q, _, hQ⟩ := inverseWishartExistence ν hν
  have hP : InverseWishart.IsInverseWishart ν P := by
    intro N
    change (P : Measure InverseWishart.InfiniteHermitian).map (OV.MatrixModel.corner (N + 1)) = _
    rw [OV.Ensembles.canonicalInverseLaguerreMatrixLaw_corner_density]
    exact inverseLaguerreLebesgueLaw_eq ν hν _
  have he : M = P := (hQ M hM).trans (hQ P hP).symm
  subst M
  have hinv : OV.MatrixModel.FiniteBlockInvariant (P : Measure InverseWishart.InfiniteHermitian) :=
    (OV.MatrixModel.finiteBlockInvariant_iff_unitaryInfinityInvariant _).mpr
      (OV.Ensembles.canonicalInverseLaguerreMatrixInput η).matrixLaw_invariant
  intro N U
  rw [← infiniteConjugate_star_eq U]
  exact hinv N (star U)

#print axioms finiteWeylFormula
#print axioms finiteEigenvalueIdentification
#print axioms inverseLaguerreLebesgueLaw_eq
#print axioms finiteWishart_map_scaledInverse
#print axioms inverseWishartExistence
#print axioms matrixCornerConsistency
#print axioms inverseWishart_invariant

end InverseWishart.NativeReuseCheck
