import NativeOrbital
import Mathlib.Probability.Independence.Integration

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace InverseWishart.NativeReuseCheck

open OV.MatrixModel
open OrbitalBetaRandomEntire

private abbrev GaussianInput := InfiniteHermitian × ((ℕ → ℕ → ℂ) × (ℕ → ℕ → ℂ))

private noncomputable def sampleMatrix (s : OV.Parameters × GaussianInput) :
    InfiniteHermitian := equation8 s.1 s.2.1 s.2.2.1 s.2.2.2

private theorem measurable_sampleMatrix : Measurable sampleMatrix := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  have hs (a : OV.Parameters → ℕ → ℝ) (ha : ∀ k, Measurable (fun p => a p k))
      (z : (OV.Parameters × GaussianInput) → ℕ → ℕ → ℂ) (hz : Measurable z) :
      Measurable (fun s => (rankOneSeries (a s.1) (z s)).val i j) := by
    change Measurable (fun s =>
      ∑'[SummationFilter.conditional ℕ] k, (a s.1 k : ℂ) * (centeredRankOne (z s k)).val i j)
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.tsum
    intro k
    have hp : Measurable (fun s : OV.Parameters × GaussianInput => (a s.1 k : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp ((ha k).comp measurable_fst)
    have hzk := (measurable_pi_apply k).comp hz
    have hi := (measurable_pi_apply i).comp hzk
    have hj := (measurable_pi_apply j).comp hzk
    exact (hp.mul ((hi.mul (continuous_star.measurable.comp hj)).sub measurable_const)).stronglyMeasurable
  have hpos := hs OV.Parameters.pos (fun k => (OV.Parameters.continuous_pos k).measurable)
    (fun s => s.2.2.1) (by fun_prop)
  have hneg := hs OV.Parameters.neg (fun k => (OV.Parameters.continuous_neg k).measurable)
    (fun s => s.2.2.2) (by fun_prop)
  have hγ := Complex.continuous_ofReal.measurable.comp
    (OV.Parameters.continuous_gamma1.measurable.comp (measurable_fst : Measurable
      (Prod.fst : OV.Parameters × GaussianInput → OV.Parameters)))
  have hγ₂ := Complex.continuous_ofReal.measurable.comp
    (Real.continuous_sqrt.measurable.comp (OV.Parameters.measurable_gamma2.comp
      (measurable_fst : Measurable (Prod.fst : OV.Parameters × GaussianInput → OV.Parameters))))
  have hG : Measurable (fun s : OV.Parameters × GaussianInput => s.2.1.val i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      (measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)))
  exact (((hγ.mul measurable_const).add (hγ₂.mul hG)).add hpos).sub hneg

/-- A jointly measurable realization of the native pure matrix laws. -/
noncomputable def nativePureMatrixKernel : Kernel OV.Parameters InfiniteHermitian :=
  (Kernel.id ×ₖ Kernel.const OV.Parameters equation8InputLaw).map sampleMatrix

theorem nativePureMatrixKernel_apply (p : OV.Parameters) :
    nativePureMatrixKernel p = (equation8Law p : Measure InfiniteHermitian) := by
  unfold nativePureMatrixKernel
  rw [Kernel.map_apply _ measurable_sampleMatrix, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map measurable_sampleMatrix measurable_prodMk_left]
  rfl

instance : IsMarkovKernel nativePureMatrixKernel := by
  constructor
  intro p
  rw [nativePureMatrixKernel_apply]
  infer_instance

private abbrev thetaOne : OrbitalBeta.Draft.PositiveTheta := ⟨1, zero_lt_one⟩

private noncomputable def coreKernel :
    Kernel OrbitalBeta.Draft.Omega OrbitalBeta.Draft.Array :=
  ⟨fun p => ((OrbitalBeta.boundaryInterface thetaOne).pure p : Measure OrbitalBeta.Draft.Array),
    Measure.measurable_measure.mpr (OrbitalBeta.boundaryInterface thetaOne).mixture.1⟩

private noncomputable def arrayKernel : Kernel OV.Parameters OV.InterlacingArray :=
  (coreKernel.comap ofParameters measurable_ofParameters).map packArray

private theorem arrayKernel_mix (m : ProbabilityMeasure OV.Parameters) :
    arrayKernel ∘ₘ (m : Measure OV.Parameters) =
      (boundaryAtOne.mixtureLaw m : Measure OV.InterlacingArray) := by
  let μ := m.map ofParameters
  have hc : coreKernel ∘ₘ (μ : Measure OrbitalBeta.Draft.Omega) =
      ((OrbitalBeta.boundaryInterface thetaOne).mix μ : Measure OrbitalBeta.Draft.Array) := by
    ext s hs
    rw [Measure.bind_apply hs coreKernel.aemeasurable]
    exact (((OrbitalBeta.boundaryInterface thetaOne).mixture.2.1 μ).2 s hs).symm
  change arrayKernel ∘ₘ (m : Measure OV.Parameters) = Measure.map packArray
    ((OrbitalBeta.boundaryInterface thetaOne).mix μ : Measure OrbitalBeta.Draft.Array)
  rw [← hc, Measure.map_comp _ _ measurable_packArray]
  ext s hs
  rw [Measure.bind_apply hs arrayKernel.aemeasurable, Measure.bind_apply hs (Kernel.aemeasurable _)]
  change _ = ∫⁻ p, (coreKernel.map packArray) p s
    ∂((m : Measure OV.Parameters).map ofParameters)
  rw [lintegral_map ((coreKernel.map packArray).measurable_coe hs) measurable_ofParameters]
  apply lintegral_congr
  intro p
  rw [arrayKernel, Kernel.map_apply _ measurable_packArray, Kernel.comap_apply,
    Kernel.map_apply _ measurable_packArray]

private theorem arrayKernel_pure (p : OV.Parameters) :
    arrayKernel p = (boundaryAtOne.mixtureLaw (diracProba p) : Measure OV.InterlacingArray) := by
  have h := congrArg (fun q : ProbabilityMeasure OV.InterlacingArray => (q : Measure OV.InterlacingArray))
    (nativeBoundaryTheorems_mixture_dirac thetaOne p)
  rw [arrayKernel, Kernel.map_apply _ measurable_packArray, Kernel.comap_apply]
  exact h.symm

private theorem nativePureMatrixKernel_map_cornerArray :
    nativePureMatrixKernel.map cornerArray = arrayKernel := by
  ext p s hs
  have hEq : (nativePureMatrixKernel.map cornerArray) p = arrayKernel p := by
    rw [Kernel.map_apply _ measurable_cornerArray, nativePureMatrixKernel_apply,
      equation8Law_eq_pureBoundaryMatrixLaw boundaryAtOne pureDiagonalAtOne, arrayKernel_pure]
    exact congrArg (fun q : ProbabilityMeasure OV.InterlacingArray => (q : Measure OV.InterlacingArray))
      (matrixFromArray_cornerArray _ _)
  exact congrArg (fun μ : Measure OV.InterlacingArray => μ s) hEq

private theorem nativePureMatrixKernel_apply_invariant (p : OV.Parameters) :
    InfiniteInvariant (nativePureMatrixKernel p) := by
  rw [nativePureMatrixKernel_apply]
  exact equation8Law_invariant p

private theorem matrixMixture_invariant (m : ProbabilityMeasure OV.Parameters) :
    InfiniteInvariant (nativePureMatrixKernel ∘ₘ (m : Measure OV.Parameters)) := by
  apply (infiniteInvariant_iff_finiteBlockInvariant _).mpr
  intro N U
  rw [Measure.map_comp _ _ (measurable_infiniteConjugate U)]
  congr 1
  ext p s hs
  have hEq : (nativePureMatrixKernel.map (infiniteConjugate U)) p = nativePureMatrixKernel p :=
    (Kernel.map_apply _ (measurable_infiniteConjugate U) p).trans
      (((infiniteInvariant_iff_finiteBlockInvariant _).mp (nativePureMatrixKernel_apply_invariant p)) N U)
  exact congrArg (fun μ : Measure InfiniteHermitian => μ s) hEq

/-- The Orbital Beta boundary law integrates the native pure matrix kernel to the original matrix law. -/
theorem nativeMatrixMixture (M : ProbabilityMeasure InfiniteHermitian)
    (hI : InfiniteInvariant (M : Measure InfiniteHermitian)) :
    nativePureMatrixKernel ∘ₘ (matrixBoundaryLaw boundaryAtOne M hI : Measure OV.Parameters) =
      (M : Measure InfiniteHermitian) := by
  apply invariant_eq_of_cornerArray_law_eq _ _ (matrixMixture_invariant _) hI
  rw [Measure.map_comp _ _ measurable_cornerArray, nativePureMatrixKernel_map_cornerArray, arrayKernel_mix]
  exact congrArg (fun Q : ProbabilityMeasure OV.InterlacingArray => (Q : Measure OV.InterlacingArray))
    (boundaryAtOne.mixtureLaw_boundaryLaw _ _)

/-- Uniqueness of the literal matrix mixture follows from the array classification. -/
theorem nativeMatrixMixture_unique {m n : ProbabilityMeasure OV.Parameters}
    (h : nativePureMatrixKernel ∘ₘ (m : Measure OV.Parameters) =
      nativePureMatrixKernel ∘ₘ (n : Measure OV.Parameters)) : m = n := by
  have ha := congrArg (Measure.map cornerArray) h
  simp_rw [Measure.map_comp _ _ measurable_cornerArray, nativePureMatrixKernel_map_cornerArray,
    arrayKernel_mix] at ha
  have hb := ProbabilityMeasure.toMeasure_injective ha
  exact boundaryAtOne.lawEquiv.injective (Subtype.ext hb)

/-- The receiving project's kernel on its literal Olshanski–Vershik parameter space. -/
noncomputable def spectralKernel : Kernel Omega InfiniteHermitian :=
  nativePureMatrixKernel.comap parametersEquiv.symm parametersEquiv.symm.measurable

instance : IsMarkovKernel spectralKernel := by
  unfold spectralKernel
  infer_instance

theorem spectralKernel_invariant (ω : Omega) : UnitarilyInvariant (spectralKernel ω) :=
  (nativeInvariant_iff _).mp (nativePureMatrixKernel_apply_invariant (parametersEquiv.symm ω))

private theorem spectralKernel_comp_map (m : ProbabilityMeasure OV.Parameters) :
    spectralKernel ∘ₘ (m.map parametersEquiv : Measure Omega) =
      nativePureMatrixKernel ∘ₘ (m : Measure OV.Parameters) := by
  ext s hs
  rw [Measure.bind_apply hs spectralKernel.aemeasurable, Measure.bind_apply hs nativePureMatrixKernel.aemeasurable]
  change (∫⁻ ω, spectralKernel ω s ∂((m : Measure OV.Parameters).map parametersEquiv)) = _
  rw [lintegral_map (spectralKernel.measurable_coe hs) parametersEquiv.measurable]
  simp only [spectralKernel, Kernel.comap_apply, MeasurableEquiv.symm_apply_apply]

/-- Exact recovery, mixture identity and uniqueness for every invariant matrix probability. -/
theorem spectralMixingRecovery (M : ProbabilityMeasure InfiniteHermitian)
    (hI : UnitarilyInvariant (M : Measure InfiniteHermitian)) :
    ∃ m : ProbabilityMeasure Omega, IsSpectralMixing spectralKernel M m ∧
      (∀ m', IsSpectralMixing spectralKernel M m' → m' = m) ∧
      ∃ r : InfiniteHermitian → Omega, Measurable r ∧
        (∀ᵐ A ∂(M : Measure InfiniteHermitian), Recovers A (r A)) ∧
        (M : Measure InfiniteHermitian).map r = (m : Measure Omega) := by
  let hIn := (nativeInvariant_iff _).mpr hI
  let n := matrixBoundaryLaw boundaryAtOne M hIn
  let m := n.map parametersEquiv
  have hm : IsSpectralMixing spectralKernel M m :=
    (spectralKernel_comp_map n).trans (nativeMatrixMixture M hIn)
  refine ⟨m, hm, ?_, ?_⟩
  · intro m' hm'
    let n' := m'.map parametersEquiv.symm
    have he : n'.map parametersEquiv = m' := by
      apply ProbabilityMeasure.toMeasure_injective
      change ((m' : Measure Omega).map parametersEquiv.symm).map parametersEquiv = _
      rw [Measure.map_map parametersEquiv.measurable parametersEquiv.symm.measurable]
      simp only [show parametersEquiv ∘ parametersEquiv.symm = id from
        funext parametersEquiv.apply_symm_apply, Measure.map_id]
    have hn' : nativePureMatrixKernel ∘ₘ (n' : Measure OV.Parameters) =
        nativePureMatrixKernel ∘ₘ (n : Measure OV.Parameters) := by
      rw [← spectralKernel_comp_map n', ← spectralKernel_comp_map n, he]
      exact hm'.trans hm.symm
    exact he.symm.trans (congrArg (fun a : ProbabilityMeasure OV.Parameters => a.map parametersEquiv)
      (nativeMatrixMixture_unique hn'))
  · obtain ⟨r, hr, hrec, hmap⟩ := nativeBoundaryRecovery boundaryAtOne M hIn
    exact ⟨r, hr, hrec, congrArg (fun μ : ProbabilityMeasure Omega => (μ : Measure Omega)) hmap⟩

/-- Theorem 3.2 for the literal spectral kernel, including weak convergence
of the finite-corner pushforwards on the parameter space. -/
theorem spectralMixingRecovery_weak (M : ProbabilityMeasure InfiniteHermitian)
    (hI : UnitarilyInvariant (M : Measure InfiniteHermitian)) :
    ∃ m : ProbabilityMeasure Omega, IsSpectralMixing spectralKernel M m ∧
      (∀ m', IsSpectralMixing spectralKernel M m' → m' = m) ∧
      (∃ r : InfiniteHermitian → Omega, Measurable r ∧
        (∀ᵐ A ∂(M : Measure InfiniteHermitian), Recovers A (r A)) ∧ M.map r = m) ∧
      Tendsto (fun N => M.map (recoverAtRank N)) atTop (𝓝 m) := by
  obtain ⟨m, hm, hu, r, hr, hrec, hmap⟩ := spectralMixingRecovery M hI
  have he : M.map r = m := ProbabilityMeasure.toMeasure_injective hmap
  refine ⟨m, hm, hu, ⟨r, hr, hrec, he⟩, ?_⟩
  rw [← he]
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  simp only [ProbabilityMeasure.toMeasure_map]
  simp_rw [integral_map (measurable_recoverAtRank _).aemeasurable
    f.continuous.measurable.aestronglyMeasurable]
  rw [integral_map hr.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  exact tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun N => (f.continuous.measurable.comp (measurable_recoverAtRank N)).aestronglyMeasurable)
    (integrable_const ‖f‖)
    (fun N => Eventually.of_forall fun A => f.norm_coe_le_norm (recoverAtRank N A))
    (hrec.mono fun A hA => (f.continuous.tendsto _).comp (tendsto_recoverAtRank hA))

private theorem recovers_unique {A : InfiniteHermitian} {ω₁ ω₂ : Omega}
    (h₁ : Recovers A ω₁) (h₂ : Recovers A ω₂) : ω₁ = ω₂ := by
  apply Subtype.ext
  exact Prod.ext (Prod.ext (funext fun i => tendsto_nhds_unique (h₁.1 i) (h₂.1 i))
    (funext fun i => tendsto_nhds_unique (h₁.2.1 i) (h₂.2.1 i)))
    (Prod.ext (tendsto_nhds_unique h₁.2.2.1 h₂.2.2.1) (tendsto_nhds_unique h₁.2.2.2 h₂.2.2.2))

private theorem spectralKernel_dirac_mix (ω : Omega) :
    spectralKernel ∘ₘ (diracProba ω : Measure Omega) = spectralKernel ω :=
  Measure.dirac_bind spectralKernel.measurable ω

/-- Pure matrix kernels are ergodic for the finite unitary block conjugations. -/
theorem spectralKernel_ergodic (ω : Omega) : Ergodic (spectralKernel ω) := by
  classical
  let μ := spectralKernel ω
  let M : ProbabilityMeasure InfiniteHermitian := ⟨μ, inferInstance⟩
  have hI : UnitarilyInvariant μ := spectralKernel_invariant ω
  obtain ⟨m, _, huniq, r, hr, hrec, hrmap⟩ := spectralMixingRecovery M hI
  have hm : diracProba ω = m := huniq _ (spectralKernel_dirac_mix ω)
  rw [← hm] at hrmap
  have hω : ∀ᵐ A ∂μ, r A = ω := by
    have h := (Measure.tendsto_ae_map hr.aemeasurable).eventually
      (show ∀ᵐ p ∂μ.map r, p = ω by
        rw [show μ.map r = Measure.dirac ω from hrmap]
        rw [ae_dirac_eq]
        exact Filter.eventually_pure.mpr rfl)
    exact h
  have hpure : ∀ᵐ A ∂μ, Recovers A ω := by
    filter_upwards [hrec, hω] with A hA he
    rwa [← he]
  intro S hS hSinv
  by_cases hμS : μ S = 0
  · exact Or.inl hμS
  · right
    let σ := (μ S)⁻¹ • μ.restrict S
    have hσprob : IsProbabilityMeasure σ := by
      constructor
      change ((μ S)⁻¹ • μ.restrict S) univ = 1
      rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
        ENNReal.inv_mul_cancel hμS (measure_ne_top _ _)]
    let Q : ProbabilityMeasure InfiniteHermitian := ⟨σ, hσprob⟩
    have hσac : σ ≪ μ := Measure.smul_absolutelyContinuous.trans Measure.absolutelyContinuous_restrict
    have hσinv : UnitarilyInvariant σ := by
      intro N U
      have hmap := Measure.restrict_map (continuous_conjugate U).measurable hS (μ := μ)
      rw [hSinv N U, hI N U] at hmap
      change ((μ S)⁻¹ • μ.restrict S).map (conjugate U) = (μ S)⁻¹ • μ.restrict S
      rw [Measure.map_smul _ (continuous_conjugate U).measurable.aemeasurable, ← hmap]
    obtain ⟨n, hn, _, t, ht, htrec, htmap⟩ := spectralMixingRecovery Q hσinv
    have htω : t =ᵐ[σ] fun _ => ω := by
      filter_upwards [htrec, hσac.ae_le hpure] with A hA hAw
      exact recovers_unique hA hAw
    have hnω : (n : Measure Omega) = Measure.dirac ω := by
      rw [← htmap]
      exact (Measure.map_congr htω).trans (by simp)
    have hn' : spectralKernel ∘ₘ (n : Measure Omega) = σ := hn
    rw [hnω] at hn'
    have he : μ = σ := (spectralKernel_dirac_mix ω).symm.trans hn'
    calc
      μ S = σ S := congrArg (fun x : Measure InfiniteHermitian => x S) he
      _ = 1 := by
        change ((μ S)⁻¹ • μ.restrict S) S = 1
        rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hS, Set.inter_self,
          ENNReal.inv_mul_cancel hμS (measure_ne_top _ _)]

private theorem characteristicAtOne (ω : Omega) (t : ℝ) :
    OrbitalBeta.Draft.characteristic (ofParameters (parametersEquiv.symm ω)) (.finite thetaOne) t =
      ovCharacteristic ω t := by
  let p := parametersEquiv.symm ω
  have hplus (i : ℕ) : (ofParameters p).alphaPlus i = alphaPlus ω i := rfl
  have hminus (i : ℕ) : (ofParameters p).alphaMinus i = alphaMinus ω i := rfl
  have hγ : (ofParameters p).gamma1 = gamma1 ω := rfl
  have hγ₂ : (ofParameters p).gamma2 = gamma2 ω := rfl
  have hg (a : ℝ) : OrbitalBeta.Draft.gammaFactor a 1 t =
      Complex.exp (-Complex.I * (a : ℂ) * (t : ℂ)) / (1 - Complex.I * (a : ℂ) * (t : ℂ)) := by
    simp only [OrbitalBeta.Draft.gammaFactor, Complex.ofReal_one, div_one, Complex.cpow_one]
  have hpos (i : ℕ) : OrbitalBeta.Draft.gammaFactor (alphaPlus ω i) 1 t =
      Complex.exp (-Complex.I * (alphaPlus ω i : ℂ) * (t : ℂ)) /
        (1 - Complex.I * (alphaPlus ω i : ℂ) * (t : ℂ)) := hg _
  have hneg (i : ℕ) : OrbitalBeta.Draft.gammaFactor (-alphaMinus ω i) 1 t =
      Complex.exp (Complex.I * (alphaMinus ω i : ℂ) * (t : ℂ)) /
        (1 + Complex.I * (alphaMinus ω i : ℂ) * (t : ℂ)) := by
    rw [hg, Complex.ofReal_neg]
    simp only [mul_neg, neg_mul, neg_neg, sub_neg_eq_add]
  have he : (gamma2 ω : ℂ) * (t : ℂ)^2 / (2 * ((1 : ℝ) : ℂ)) =
      (((gamma2 ω / 2) * t^2 : ℝ) : ℂ) := by
    push_cast
    ring
  change OrbitalBeta.Draft.characteristic (ofParameters p) (.finite thetaOne) t = _
  simp only [OrbitalBeta.Draft.characteristic, ovCharacteristic, hγ, hγ₂, hplus, hminus,
    show thetaOne.val = (1 : ℝ) from rfl, he, hpos, hneg]

private theorem spectralKernel_diagonalLaw (ω : Omega) :
    (spectralKernel ω).map infiniteRealDiagonal = Measure.infinitePi
      (fun _ : ℕ => OrbitalBeta.Draft.finiteDiagonalLaw thetaOne (ofParameters (parametersEquiv.symm ω))) := by
  rw [spectralKernel, Kernel.comap_apply, nativePureMatrixKernel_apply,
    equation8Law_eq_pureBoundaryMatrixLaw boundaryAtOne pureDiagonalAtOne,
    pureBoundaryMatrixLaw_diagonal]
  exact nativeBoundaryTheorems_pure_joint_diagonal thetaOne (parametersEquiv.symm ω)

/-- The pure matrix law has the paper's finite joint diagonal characteristic function. -/
theorem spectralKernel_characteristic (ω : Omega) (N : ℕ) (r : Fin N → ℝ) :
    (∫ A, Complex.exp (Complex.I *
      (((∑ j : Fin N, r j * (A.val j.val j.val).re) : ℝ) : ℂ)) ∂spectralKernel ω) =
      ∏ j : Fin N, ovCharacteristic ω (r j) := by
  let L := OrbitalBeta.Draft.finiteDiagonalLaw thetaOne (ofParameters (parametersEquiv.symm ω))
  let μ := Measure.infinitePi (fun _ : ℕ => L)
  let X (j : Fin N) (x : ℕ → ℝ) := x j.val
  let f (j : Fin N) (x : ℝ) := Complex.exp (Complex.I * (r j : ℂ) * (x : ℂ))
  have hf (j : Fin N) : Continuous (f j) := by dsimp [f]; fun_prop
  have hX (j : Fin N) : Measurable (X j) := measurable_pi_apply j.val
  have h_ind : iIndepFun X μ := by
    have h := iIndepFun_infinitePi (P := fun _ : ℕ => L)
      (X := fun _ : ℕ => (id : ℝ → ℝ)) (fun _ => measurable_id)
    exact h.precomp Fin.val_injective
  have hExp (x : ℕ → ℝ) : Complex.exp (Complex.I * ((∑ j : Fin N, r j * x j.val : ℝ) : ℂ)) =
      ∏ j, f j (X j x) := by
    simp only [f, X, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Complex.exp_sum, mul_assoc]
  have hM : (spectralKernel ω).map infiniteRealDiagonal = μ := spectralKernel_diagonalLaw ω
  calc
    _ = ∫ x, (∏ j, f j (X j x)) ∂μ := by
      rw [← hM, integral_map measurable_infiniteRealDiagonal.aemeasurable]
      · apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun A => hExp (infiniteRealDiagonal A))
      · exact (continuous_finsetProd _ fun j _ => (hf j).comp (continuous_apply j.val)).aestronglyMeasurable
    _ = ∏ j, ∫ x, f j (X j x) ∂μ := h_ind.integral_fun_prod_comp
      (fun j => (hX j).aemeasurable) (fun j => (hf j).aestronglyMeasurable)
    _ = _ := by
      apply Finset.prod_congr rfl
      intro j _
      have hL : μ.map (X j) = L := Measure.infinitePi_map_eval _ j.val
      rw [← integral_map (hX j).aemeasurable (hf j).aestronglyMeasurable, hL,
        ← characteristicAtOne, ← OrbitalBeta.Foundations.charFun_finiteDiagonalLaw]
      rw [charFun_apply_real]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => congrArg Complex.exp (by ring)

theorem spectralKernel_isOVFamily : IsOVFamily spectralKernel :=
  ⟨fun ω => ⟨inferInstance, spectralKernel_invariant ω, spectralKernel_ergodic ω⟩,
    spectralKernel_characteristic⟩

#print axioms nativePureMatrixKernel_apply
#print axioms nativeMatrixMixture
#print axioms nativeMatrixMixture_unique
#print axioms spectralMixingRecovery
#print axioms spectralMixingRecovery_weak
#print axioms spectralKernel_ergodic
#print axioms spectralKernel_isOVFamily

end InverseWishart.NativeReuseCheck
