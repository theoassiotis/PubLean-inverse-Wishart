import NativeBridge
import OV.Theorem31
import OV.RenormalizedPolynomials

open Filter MeasureTheory
open scoped Topology BigOperators

namespace InverseWishart.NativeReuseCheck

private def toOmega (p : OV.Parameters) : InverseWishart.Omega :=
  ⟨p.coordinates, p.pos_ordered, p.neg_ordered, p.pos_nonneg, p.neg_nonneg,
    p.pos_sq_summable, p.neg_sq_summable, p.delta_nonneg, p.square_sum_le⟩

private def fromOmega (ω : InverseWishart.Omega) : OV.Parameters where
  pos := alphaPlus ω
  neg := alphaMinus ω
  gamma1 := gamma1 ω
  delta := delta ω
  pos_ordered := ω.property.1
  neg_ordered := ω.property.2.1
  pos_nonneg := ω.property.2.2.1
  neg_nonneg := ω.property.2.2.2.1
  pos_sq_summable := ω.property.2.2.2.2.1
  neg_sq_summable := ω.property.2.2.2.2.2.1
  square_sum_le := ω.property.2.2.2.2.2.2.2

/-- The native boundary parameters use the same Borel coordinates and squared-mass bound. -/
def parametersEquiv : OV.Parameters ≃ᵐ InverseWishart.Omega where
  toFun := toOmega
  invFun := fromOmega
  left_inv := by
    intro p
    apply OV.Parameters.coordinates_injective
    rfl
  right_inv := by
    intro ω
    apply Subtype.ext
    rfl
  measurable_toFun := OV.Parameters.continuous_coordinates.measurable.subtype_mk
  measurable_invFun := by
    apply Continuous.measurable
    apply continuous_induced_rng.mpr
    exact continuous_subtype_val

private theorem positive_normalizedRow (A : InverseWishart.InfiniteHermitian) (N i : ℕ) :
    ((OV.MatrixModel.cornerArray A).normalizedRows N).pos i = alphaPlusAt N A i := by
  unfold OV.Tuple.pos alphaPlusAt
  by_cases hi : i < N
  · rw [dite_eq_left hi, dite_eq_left hi]
    change max (eigenvalues (corner N A) ⟨i, hi⟩ / (N : ℝ)) 0 =
      max (eigenvalues (corner N A) ⟨i, hi⟩) 0 / (N : ℝ)
    rw [← max_div_div_right (Nat.cast_nonneg (α := ℝ) N), zero_div]
  · rw [dite_eq_right hi, dite_eq_right hi]

private theorem negative_normalizedRow (A : InverseWishart.InfiniteHermitian) (N i : ℕ) :
    ((OV.MatrixModel.cornerArray A).normalizedRows N).neg i = alphaMinusAt N A i := by
  unfold OV.Tuple.neg alphaMinusAt
  by_cases hi : i < N
  · rw [dite_eq_left hi, dite_eq_left hi]
    have hrev : (⟨N - 1 - i, by omega⟩ : Fin N) = Fin.rev ⟨i, hi⟩ :=
      Fin.ext (by simp [Fin.val_rev]; omega)
    rw [hrev]
    change max (-(eigenvalues (corner N A) (Fin.rev ⟨i, hi⟩) / (N : ℝ))) 0 =
      max (-eigenvalues (corner N A) (Fin.rev ⟨i, hi⟩)) 0 / (N : ℝ)
    rw [← neg_div, ← max_div_div_right (Nat.cast_nonneg (α := ℝ) N), zero_div]
  · rw [dite_eq_right hi, dite_eq_right hi]

private theorem trace_normalizedRow (A : InverseWishart.InfiniteHermitian) (N : ℕ) :
    ((OV.MatrixModel.cornerArray A).normalizedRows N).sum = traceAt N A := by
  change ∑ i : Fin N, eigenvalues (corner N A) i / (N : ℝ) = _
  rw [traceAt, Finset.sum_div]

private theorem sqTrace_normalizedRow (A : InverseWishart.InfiniteHermitian) (N : ℕ) :
    ((OV.MatrixModel.cornerArray A).normalizedRows N).sumSq = squareTraceAt N A := by
  change ∑ i : Fin N, (eigenvalues (corner N A) i / (N : ℝ)) ^ 2 = _
  simp only [div_pow, squareTraceAt, Finset.sum_div]

/-- Coordinate recovery for the literal corner eigenvalue normalization in Theorem 3.2. -/
theorem recovers_of_nativeConditions {A : InverseWishart.InfiniteHermitian} {p : OV.Parameters}
    (h : OV.Conditions (OV.MatrixModel.cornerArray A).normalizedRows p) :
    Recovers A (parametersEquiv p) := by
  obtain ⟨hp, hn, ht, hd⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    change Tendsto _ _ (𝓝 (p.pos i))
    simpa only [positive_normalizedRow] using hp i
  · intro i
    change Tendsto _ _ (𝓝 (p.neg i))
    simpa only [negative_normalizedRow] using hn i
  · change Tendsto _ _ (𝓝 p.gamma1)
    simpa only [trace_normalizedRow] using ht
  · change Tendsto _ _ (𝓝 p.delta)
    simpa only [sqTrace_normalizedRow] using hd

/-- The actual finite-corner parameter map `r_N` of Section 3. The native tuple
constructor splits the squared mass between the two padded sequences. -/
noncomputable def recoverAtRank (N : ℕ) (A : InfiniteHermitian) : Omega :=
  parametersEquiv (((OV.MatrixModel.cornerArray A).normalizedRows N).toParameters 0)

theorem recoverAtRank_coordinates (N : ℕ) (A : InfiniteHermitian) :
    (recoverAtRank N A).val =
      ((alphaPlusAt N A, alphaMinusAt N A), (traceAt N A, squareTraceAt N A)) := by
  apply Prod.ext
  · exact Prod.ext (funext (positive_normalizedRow A N)) (funext (negative_normalizedRow A N))
  · apply Prod.ext
    · change ((OV.MatrixModel.cornerArray A).normalizedRows N).sum - 0 = _
      rw [sub_zero, trace_normalizedRow]
    · exact sqTrace_normalizedRow A N

theorem measurable_recoverAtRank (N : ℕ) : Measurable (recoverAtRank N) := by
  have hF := (finiteWeylFormula N).1.comp (continuous_corner N).measurable
  have h (i : Fin N) : Measurable (fun A : InfiniteHermitian => eigenvalues (corner N A) i) :=
    (measurable_pi_apply i).comp hF
  apply Measurable.subtype_mk
  change Measurable (fun A => (recoverAtRank N A).val)
  simp_rw [recoverAtRank_coordinates]
  refine (Measurable.prodMk ?_ ?_).prodMk (Measurable.prodMk ?_ ?_)
  · apply measurable_pi_iff.mpr
    intro i
    by_cases hi : i < N
    · simp only [alphaPlusAt, dite_eq_left hi]
      exact ((h ⟨i, hi⟩).max measurable_const).div_const _
    · simp only [alphaPlusAt, dite_eq_right hi, measurable_const]
  · apply measurable_pi_iff.mpr
    intro i
    by_cases hi : i < N
    · simp only [alphaMinusAt, dite_eq_left hi]
      exact ((h (Fin.rev ⟨i, hi⟩)).neg.max measurable_const).div_const _
    · simp only [alphaMinusAt, dite_eq_right hi, measurable_const]
  · exact (Finset.measurable_sum _ (fun i _ => h i)).div_const _
  · exact (Finset.measurable_sum _ (fun i _ => (h i).pow_const 2)).div_const _

theorem tendsto_recoverAtRank {A : InfiniteHermitian} {ω : Omega} (h : Recovers A ω) :
    Tendsto (fun N => recoverAtRank N A) atTop (𝓝 ω) := by
  apply tendsto_subtype_rng.mpr
  simp_rw [recoverAtRank_coordinates]
  exact ((tendsto_pi_nhds.mpr h.1).prodMk_nhds (tendsto_pi_nhds.mpr h.2.1)).prodMk_nhds
    (h.2.2.1.prodMk_nhds h.2.2.2)

/-- Definition 3.1. Existence of real coordinate limits already implies
admissibility of the limiting parameter. -/
theorem exists_recovers_iff_tendsto_coordinates (A : InfiniteHermitian) :
    (∃ ω : Omega, Recovers A ω) ↔
      ∃ p : ParameterCoordinates, Tendsto (fun N => (recoverAtRank N A).val) atTop (𝓝 p) := by
  constructor
  · rintro ⟨ω, hω⟩
    exact ⟨ω.val, continuous_subtype_val.continuousAt.tendsto.comp (tendsto_recoverAtRank hω)⟩
  · rintro ⟨p, hp⟩
    have hmem := OV.Parameters.isClosedEmbedding_coordinates.isClosed_range.mem_of_tendsto hp
      (Eventually.of_forall fun N =>
        show (recoverAtRank N A).val ∈ Set.range OV.Parameters.coordinates from
          ⟨parametersEquiv.symm (recoverAtRank N A), rfl⟩)
    obtain ⟨q, rfl⟩ := hmem
    change Tendsto (fun N => (recoverAtRank N A).val) atTop (𝓝 (parametersEquiv q).val) at hp
    simp_rw [recoverAtRank_coordinates] at hp
    exact ⟨parametersEquiv q, tendsto_pi_nhds.mp hp.fst_nhds.fst_nhds,
      tendsto_pi_nhds.mp hp.fst_nhds.snd_nhds, hp.snd_nhds.fst_nhds, hp.snd_nhds.snd_nhds⟩

/-- Measurable recovery from actual infinite Hermitian corners with its specified pushforward law. -/
theorem nativeBoundaryRecovery (B : OV.Orbital.BoundaryTheorems 1 zero_lt_one)
    (M : ProbabilityMeasure InverseWishart.InfiniteHermitian)
    (hM : OV.MatrixModel.InfiniteInvariant (M : Measure InverseWishart.InfiniteHermitian)) :
    ∃ r : InverseWishart.InfiniteHermitian → InverseWishart.Omega, Measurable r ∧
      (∀ᵐ A ∂(M : Measure InverseWishart.InfiniteHermitian), Recovers A (r A)) ∧
      M.map r = (OV.MatrixModel.matrixBoundaryLaw B M hM).map parametersEquiv := by
  obtain ⟨ω, hω, hlaw, hov⟩ := B.exists_boundary (M.map OV.MatrixModel.cornerArray)
    (OV.MatrixModel.invariant_cornerArray_coherent M hM)
  let v := OV.MatrixModel.cornerArray
  let r := parametersEquiv ∘ ω ∘ v
  have hv : Measurable v := OV.MatrixModel.measurable_cornerArray
  have hr := parametersEquiv.measurable.comp (hω.comp hv)
  refine ⟨r, hr, ?_, ?_⟩
  · have ha := (Measure.tendsto_ae_map hv.aemeasurable).eventually hov
    filter_upwards [ha] with A hA
    exact recovers_of_nativeConditions hA
  · have he : M.map r = ((M.map v).map ω).map parametersEquiv := by
      apply ProbabilityMeasure.toMeasure_injective
      change (M : Measure InverseWishart.InfiniteHermitian).map r =
        (((M : Measure InverseWishart.InfiniteHermitian).map v).map ω).map parametersEquiv
      rw [Measure.map_map hω hv, Measure.map_map parametersEquiv.measurable (hω.comp hv)]
    exact he.trans (congrArg (fun μ => μ.map parametersEquiv) hlaw)

#print axioms parametersEquiv
#print axioms recovers_of_nativeConditions
#print axioms recoverAtRank_coordinates
#print axioms measurable_recoverAtRank
#print axioms exists_recovers_iff_tendsto_coordinates
#print axioms nativeBoundaryRecovery

end InverseWishart.NativeReuseCheck
