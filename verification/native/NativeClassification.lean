import NativeMixing
import OV.DiagonalDetermination
import Mathlib.MeasureTheory.Measure.Typeclasses.ZeroOne

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace InverseWishart.NativeReuseCheck

/-- The joint characteristic functions in Theorem 1.1 determine an invariant matrix law. -/
theorem invariant_eq_of_corner_characteristic {μ ξ : Measure InfiniteHermitian}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    (hμ : UnitarilyInvariant μ) (hξ : UnitarilyInvariant ξ)
    (h : ∀ (N : ℕ) (r : Fin N → ℝ),
      (∫ A, Complex.exp (Complex.I *
        (((∑ j : Fin N, r j * (A.val j.val j.val).re) : ℝ) : ℂ)) ∂μ) =
      ∫ A, Complex.exp (Complex.I *
        (((∑ j : Fin N, r j * (A.val j.val j.val).re) : ℝ) : ℂ)) ∂ξ) :
    μ = ξ := by
  classical
  have hμ' := (nativeInvariant_iff μ).mpr hμ
  have hξ' := (nativeInvariant_iff ξ).mpr hξ
  apply OV.MatrixModel.eq_of_corner_laws_eq μ ξ
  intro N
  apply OV.MatrixModel.invariant_eq_of_realDiagonal_law_eq _ _ (hμ' N) (hξ' N)
  rw [Measure.map_map (OV.MatrixModel.measurable_realDiagonal N)
      (OV.MatrixModel.measurable_corner N),
    Measure.map_map (OV.MatrixModel.measurable_realDiagonal N)
      (OV.MatrixModel.measurable_corner N)]
  let D : InfiniteHermitian → Fin N → ℝ :=
    OV.MatrixModel.realDiagonal ∘ OV.MatrixModel.corner N
  have hD : Measurable D := (OV.MatrixModel.measurable_realDiagonal N).comp
    (OV.MatrixModel.measurable_corner N)
  change μ.map D = ξ.map D
  apply Measure.ext_of_charFunDual
  funext L
  let r : Fin N → ℝ := fun j => L (Pi.single j 1)
  have hL (v : Fin N → ℝ) : L v = ∑ j, r j * v j := by
    have hv : (∑ j : Fin N, v j • Pi.single j (1 : ℝ)) = v := by
      ext j
      simp [Pi.single_apply, Finset.sum_apply]
    conv_lhs => rw [← hv]
    simp only [map_sum, map_smul, smul_eq_mul, r, mul_comm]
  have hf : Continuous (fun v : Fin N → ℝ => Complex.exp ((L v : ℂ) * Complex.I)) := by
    fun_prop
  rw [charFunDual_apply, charFunDual_apply,
    integral_map hD.aemeasurable hf.measurable.aestronglyMeasurable,
    integral_map hD.aemeasurable hf.measurable.aestronglyMeasurable]
  simp_rw [hL, mul_comm _ Complex.I]
  exact h N r

/-- The characteristic kernel of Theorem 1.1 is unique. -/
theorem spectralKernel_unique (κ : Kernel Omega InfiniteHermitian) (hκ : IsOVFamily κ) :
    κ = spectralKernel := by
  ext ω : 1
  let : IsProbabilityMeasure (κ ω) := (hκ.1 ω).1
  exact invariant_eq_of_corner_characteristic (hκ.1 ω).2.1 (spectralKernel_invariant ω)
    (fun N r => (hκ.2 ω N r).trans (spectralKernel_characteristic ω N r).symm)

private noncomputable def nativeAtRank (N : ℕ) (A : InfiniteHermitian) : OV.Parameters :=
  parametersEquiv.symm (recoverAtRank N A)

private theorem measurable_nativeAtRank (N : ℕ) : Measurable (nativeAtRank N) :=
  parametersEquiv.symm.measurable.comp (measurable_recoverAtRank N)

private theorem nativeAtRank_conjugate {k N : ℕ} (h : k ≤ N) (U : UnitaryMatrix k)
    (A : InfiniteHermitian) : nativeAtRank N (conjugate U A) = nativeAtRank N A := by
  apply congrArg (fun t : OV.Tuple N => t.toParameters 0)
  change (OV.MatrixModel.eigenvalues (OV.MatrixModel.corner N (conjugate U A))).normalize =
    (OV.MatrixModel.eigenvalues (OV.MatrixModel.corner N A)).normalize
  rw [← infiniteConjugate_star_eq U, OV.MatrixModel.corner_infiniteConjugate_of_ge _ _ h,
    OV.MatrixModel.eigenvalues_conjugate]

private def regularMatrices : Set InfiniteHermitian :=
  {A | ∃ p, Tendsto (fun N => nativeAtRank N A) atTop (𝓝 p)}

private theorem measurableSet_regularMatrices : MeasurableSet regularMatrices :=
  measurableSet_exists_tendsto measurable_nativeAtRank

private noncomputable def nativeLimit (fallback : OV.Parameters) (A : InfiniteHermitian) :
    OV.Parameters := open Classical in
  if h : A ∈ regularMatrices then h.choose else fallback

private theorem measurable_nativeLimit (fallback : OV.Parameters) : Measurable (nativeLimit fallback) := by
  classical
  let g : ℕ → InfiniteHermitian → OV.Parameters := fun N A =>
    if A ∈ regularMatrices then nativeAtRank N A else fallback
  have hg (N : ℕ) : Measurable (g N) :=
    (measurable_nativeAtRank N).piecewise measurableSet_regularMatrices measurable_const
  apply measurable_of_tendsto_metrizable hg
  apply tendsto_pi_nhds.mpr
  intro A
  by_cases h : A ∈ regularMatrices
  · simpa only [g, ite_eq_left h, nativeLimit, dite_eq_left h] using h.choose_spec
  · simp only [g, ite_eq_right h, nativeLimit, dite_eq_right h, tendsto_const_nhds]

private theorem nativeLimit_conjugate (fallback : OV.Parameters) {k : ℕ} (U : UnitaryMatrix k)
    (A : InfiniteHermitian) : nativeLimit fallback (conjugate U A) = nativeLimit fallback A := by
  classical
  have hEq : (fun N => nativeAtRank N (conjugate U A)) =ᶠ[atTop] (fun N => nativeAtRank N A) :=
    (eventually_ge_atTop k).mono (fun _ h => nativeAtRank_conjugate h U A)
  by_cases hA : A ∈ regularMatrices
  · have hUA : conjugate U A ∈ regularMatrices := ⟨hA.choose, hA.choose_spec.congr' hEq.symm⟩
    simp only [nativeLimit, dite_eq_left hUA, dite_eq_left hA]
    exact tendsto_nhds_unique (hUA.choose_spec.congr' hEq) hA.choose_spec
  · have hUA : conjugate U A ∉ regularMatrices := fun h =>
      hA ⟨h.choose, h.choose_spec.congr' hEq⟩
    simp only [nativeLimit, dite_eq_right hUA, dite_eq_right hA]

private theorem nativeLimit_eq_of_recovers (fallback : OV.Parameters) {A : InfiniteHermitian}
    {ω : Omega} (h : Recovers A ω) : nativeLimit fallback A = parametersEquiv.symm ω := by
  classical
  have hC : Continuous (parametersEquiv.symm : Omega → OV.Parameters) :=
    continuous_induced_rng.mpr continuous_subtype_val
  have hT : Tendsto (fun N => nativeAtRank N A) atTop (𝓝 (parametersEquiv.symm ω)) :=
    (hC.tendsto _).comp (tendsto_recoverAtRank h)
  have hA : A ∈ regularMatrices := ⟨_, hT⟩
  rw [nativeLimit, dite_eq_left hA]
  exact tendsto_nhds_unique hA.choose_spec hT

/-- Every invariant ergodic probability is one pure law, with a unique parameter. -/
theorem spectralKernel_surjective_ergodic (M : ProbabilityMeasure InfiniteHermitian)
    (hI : UnitarilyInvariant (M : Measure InfiniteHermitian))
    (hE : Ergodic (M : Measure InfiniteHermitian)) :
    ∃! ω : Omega, spectralKernel ω = (M : Measure InfiniteHermitian) := by
  classical
  obtain ⟨m, hm, hu, r, hr, hrec, hmap⟩ := spectralMixingRecovery M hI
  obtain ⟨A⟩ := (show Nonempty InfiniteHermitian from ⟨⟨0, Matrix.isHermitian_zero⟩⟩)
  let fallback := nativeAtRank 0 A
  let f := nativeLimit fallback
  have hf : Measurable f := measurable_nativeLimit fallback
  let : IsZeroOneMeasure ((M : Measure InfiniteHermitian).map f) := by
    constructor
    intro s hs
    rw [Measure.map_apply hf hs]
    apply hE _ (hf hs)
    intro k U
    ext B
    change nativeLimit fallback (conjugate U B) ∈ s ↔ nativeLimit fallback B ∈ s
    rw [nativeLimit_conjugate]
  let : IsProbabilityMeasure ((M : Measure InfiniteHermitian).map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  obtain ⟨p, hp⟩ := IsZeroOneMeasure.exists_eq_dirac (μ := (M : Measure InfiniteHermitian).map f)
  let ω := parametersEquiv p
  have hω : m = diracProba ω := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [← hmap]
    have he : r =ᵐ[(M : Measure InfiniteHermitian)] parametersEquiv ∘ f := hrec.mono fun B hB => by
      change r B = parametersEquiv (nativeLimit fallback B)
      rw [nativeLimit_eq_of_recovers fallback hB, parametersEquiv.apply_symm_apply]
    rw [Measure.map_congr he, ← Measure.map_map parametersEquiv.measurable hf, hp,
      Measure.map_dirac' parametersEquiv.measurable]
    rfl
  have hm' : spectralKernel ∘ₘ (m : Measure Omega) = (M : Measure InfiniteHermitian) := hm
  rw [hω] at hm'
  change spectralKernel ∘ₘ Measure.dirac ω = (M : Measure InfiniteHermitian) at hm'
  rw [Measure.dirac_bind spectralKernel.measurable] at hm'
  refine ⟨ω, hm', ?_⟩
  intro v hv
  have hv' : IsSpectralMixing spectralKernel M (diracProba v) :=
    (Measure.dirac_bind spectralKernel.measurable v).trans hv
  exact injective_diracProba ((hu _ hv').trans hω)

/-- The exact classification target of Theorem 1.1. -/
theorem ovClassification : Draft.OVClassification := by
  refine ⟨⟨spectralKernel, spectralKernel_isOVFamily, spectralKernel_unique⟩, ?_⟩
  intro κ hκ μ hμ hI hE
  rw [spectralKernel_unique κ hκ]
  exact spectralKernel_surjective_ergodic ⟨μ, hμ⟩ hI hE

/-- Theorem 3.2 for any kernel satisfying the characteristic specification. -/
theorem ovErgodicApproximation : Draft.OVErgodicApproximation := by
  intro κ hκ M hI
  rw [spectralKernel_unique κ hκ]
  exact spectralMixingRecovery M hI

#print axioms ovClassification
#print axioms ovErgodicApproximation

end InverseWishart.NativeReuseCheck
