module

public import InverseWishart.LaguerreFixedWindow
public import InverseWishart.UniformSmallParticles

/-! Closed forms of the estimates in Section 5 of arXiv:1901.03117v3. -/

@[expose] public section

open MeasureTheory

namespace InverseWishart

open Draft

/-- Both positive-argument branches of Lemma 5.3. -/
theorem laguerreWavefunctionBounds : LaguerreWavefunctionBounds :=
  laguerreWavefunctionBounds_of_intermediate laguerreIntermediateWavefunctionBounds

/-- Proposition 5.1, with the Laguerre wavefunction estimates supplied. -/
theorem inverseLaguerreUniformSmallParticles : UniformSmallParticles :=
  uniformSmallParticles_of_wavefunctionBounds laguerreWavefunctionBounds

/-- Proposition 5.2 for the ordinary Laguerre kernel, with the printed prefactor and cutoff. -/
theorem laguerreTail_uniformSmall (ν : ℝ) (hν : -1 < ν) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ N : ℕ, 0 < N →
      IntegrableOn (fun t : Positive => (1 / (N : ℝ)) * (laguerreKernel ν N t t / t.val))
        {t | R / (N : ℝ) < t.val} positiveLebesgue ∧
      (∫ t in {t : Positive | R / (N : ℝ) < t.val},
        (1 / (N : ℝ)) * (laguerreKernel ν N t t / t.val) ∂positiveLebesgue) < ε := by
  obtain ⟨d, hd, hsmall⟩ := inverseLaguerreUniformSmallParticles ν hν (2 * ε) (by positivity)
  refine ⟨2 / d, by positivity, fun N hN => ?_⟩
  obtain ⟨hi, hb⟩ := hsmall N hN
  obtain ⟨hI, hE⟩ := scaledInverseLaguerre_smallIntegral ν hN hd
  have hcut : (2 / (N : ℝ)) / d = (2 / d) / (N : ℝ) := by ring
  rw [hcut] at hI hE
  have hf : (fun t : Positive => (1 / (N : ℝ)) * (laguerreKernel ν N t t / t.val)) =
      fun t : Positive => (1 / 2 : ℝ) * ((2 / (N : ℝ)) * (laguerreKernel ν N t t / t.val)) := by
    funext t
    ring
  rw [hf]
  refine ⟨(hI.mp hi).const_mul _, ?_⟩
  rw [integral_const_mul, ← hE]
  linarith only [hb]

/-- Lemma 5.4, with finiteness and a single bound for all positive ranks. -/
theorem scaledInverseLaguerre_uniformTruncatedTrace (ν : ℝ) (hν : -1 < ν)
    (T : ℝ) (hT : 0 < T) :
    ∃ C : ℝ, ∀ N : ℕ, 0 < N →
      IntegrableOn (fun x : Positive => x.val * scaledInverseLaguerreKernel ν N x x)
        {x | x.val < T} positiveLebesgue ∧
      (∫ x in {x : Positive | x.val < T}, x.val * scaledInverseLaguerreKernel ν N x x
        ∂positiveLebesgue) ≤ C := by
  obtain ⟨hlarge, B, hB, hsmall⟩ := laguerreWavefunctionBounds ν hν
  obtain ⟨A, hA, hA'⟩ := hlarge 1 le_rfl
  exact ⟨T + 2 / 1 + 8 * A * Real.sqrt T + T * B * (min ν 0 + 1)⁻¹, fun _ hN =>
    scaledInverseLaguerre_smallIntegral_bound ν hν le_rfl hA hB hA' hsmall hN hT⟩

end InverseWishart
