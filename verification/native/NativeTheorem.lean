import NativeMixing
import InverseWishart.MainReduction
import InverseWishart.LaguerreHardEdge
import InverseWishart.LaguerreFixedWindow

open MeasureTheory

namespace InverseWishart.NativeReuseCheck

/-- The exact theorem obtained from the analytic and native matrix inputs. -/
theorem theorem1_6_of_analytic_inputs (hK : Draft.LaguerreHardEdgeLimit)
    (hS : LaguerreIntermediateWavefunctionBounds) : Draft.Theorem1_6 := by
  intro ν hν
  obtain ⟨M, hM, _⟩ := inverseWishartExistence ν hν
  have hI := inverseWishart_invariant ν hν M hM
  obtain ⟨m, hm, huniq, r, hr, hrec, hmap⟩ := spectralMixingRecovery M hI
  exact ⟨M, hM, spectralKernel, spectralKernel_isOVFamily, m, hm, huniq,
    inverseWishart_recovered_law finiteWeylFormula hK hS hν hM hr hrec hmap⟩

/-- Assiotis, arXiv:1901.03117v3, Theorem 1.6. -/
theorem theorem1_6 : Draft.Theorem1_6 :=
  theorem1_6_of_analytic_inputs laguerreHardEdgeLimit laguerreIntermediateWavefunctionBounds

#print axioms theorem1_6_of_analytic_inputs
#print axioms theorem1_6

end InverseWishart.NativeReuseCheck
